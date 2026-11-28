/* ==========================================================================
   WebGIS Karhutla Provinsi Sumatera Utara 2026
   Custom Dock + Spider Catchment + Thermal Heatmap + Day/Night WIB + Radar
   ========================================================================== */

(function () {
  'use strict';

  var POSKO_ICON_SVG =
    '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">' +
    '<path d="M20 13c0 5-3.5 7.5-7.66 8.95a1 1 0 0 1-.67-.01C7.5 20.5 4 18 4 13V6a1 1 0 0 1 1-1c2 0 4.5-1.2 6.24-2.72a1.17 1.17 0 0 1 1.52 0C14.51 3.81 17 5 19 5a1 1 0 0 1 1 1z"></path>' +
    '<path d="m9 12 2 2 4-4"></path></svg>';

  var CHEVRON_RIGHT_SVG =
    '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">' +
    '<path d="m9 18 6-6-6-6"></path></svg>';

  var CLOSE_ICON_SVG =
    '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">' +
    '<path d="M18 6 6 18"></path><path d="m6 6 12 12"></path></svg>';

  var PLAY_ICON_SVG =
    '<svg viewBox="0 0 24 24" fill="currentColor" aria-hidden="true">' +
    '<polygon points="6 4 20 12 6 20 6 4"></polygon></svg>';

  var PAUSE_ICON_SVG =
    '<svg viewBox="0 0 24 24" fill="currentColor" aria-hidden="true">' +
    '<rect x="6" y="4" width="4" height="16"></rect><rect x="14" y="4" width="4" height="16"></rect></svg>';

  var CLUSTER_PALETTE = ['#34d399', '#38bdf8', '#fbbf24', '#c084fc', '#fb7185', '#2dd4bf'];

  var currentOpacity = 0.42;
  var activeTab = 'posko';
  var activeSortMode = 'default';
  var searchQuery = '';
  var activeItemKey = null;
  var activeBasemapKey = 'satellite';

  var hotspotDisplayMode = 'points'; // 'points' | 'heatmap' | 'both'
  var activeDayNightFilter = 'all'; // 'all' | 'day' | 'night'
  var showAllSpiders = false;

  var poskoItems = [];
  var districtItems = [];
  var districtByName = {};
  var hotspotPoints = [];
  var totalProvinceHotspots = 0;

  var selectedDistrictLayer = null;
  var activePoskoKey = null;
  var radarLayerGroup = null;
  var spiderLayerGroup = null;
  var spiderCanvasRenderer = null;
  var currentDetailTarget = null;

  var thermalCanvas = null;
  var thermalOffscreen = null;
  var thermalLUT = null;

  var timelineDates = [];
  var timelineTimer = null;
  var timelineIndex = -1;
  var isTimelinePlaying = false;

  var MONTHS_ID = ['Jan', 'Feb', 'Mar', 'Apr', 'Mei', 'Jun', 'Jul', 'Agu', 'Sep', 'Okt', 'Nov', 'Des'];

  function formatNumberID(value) {
    var num = Number(value);
    return Number.isNaN(num) ? String(value) : num.toLocaleString('id-ID');
  }

  function escapeHtml(str) {
    return String(str)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;');
  }

  function getStatusSlug(status) {
    var s = String(status || '').toLowerCase();
    if (s.indexOf('sangat tinggi') !== -1) return 'sangat-tinggi';
    if (s === 'tinggi') return 'tinggi';
    if (s === 'sedang') return 'sedang';
    if (s === 'rendah') return 'rendah';
    if (s.indexOf('perairan') !== -1 || s.indexOf('danau') !== -1) return 'perairan';
    return 'neutral';
  }

  function haversineKm(lat1, lng1, lat2, lng2) {
    var R = 6371;
    var toRad = Math.PI / 180;
    var dLat = (lat2 - lat1) * toRad;
    var dLng = (lng2 - lng1) * toRad;
    var a =
      Math.sin(dLat / 2) * Math.sin(dLat / 2) +
      Math.cos(lat1 * toRad) * Math.cos(lat2 * toRad) *
      Math.sin(dLng / 2) * Math.sin(dLng / 2);
    return R * 2 * Math.atan2(Math.sqrt(a), Math.sqrt(1 - a));
  }

  function parseAcqDate(raw) {
    if (raw === null || raw === undefined) return null;
    var s = String(raw).trim();
    if (!s) return null;

    var y, m, d;
    var m1 = s.match(/^(\d{4})[-/](\d{1,2})[-/](\d{1,2})/);
    var m2 = s.match(/^(\d{1,2})[-/](\d{1,2})[-/](\d{4})/);

    if (m1) {
      y = Number(m1[1]);
      m = Number(m1[2]);
      d = Number(m1[3]);
    } else if (m2) {
      d = Number(m2[1]);
      m = Number(m2[2]);
      y = Number(m2[3]);
    } else {
      return { sortKey: s, label: s };
    }

    var mm = (m < 10 ? '0' : '') + m;
    var dd = (d < 10 ? '0' : '') + d;
    var monthLabel = MONTHS_ID[m - 1] || mm;
    return {
      sortKey: y + '-' + mm + '-' + dd,
      label: d + ' ' + monthLabel + ' ' + y
    };
  }

  /**
   * Parse ACQ_TIME (UTC HHMM) to WIB (UTC+7) and classify Day (06-18) vs Night (18-06).
   */
  function parseAcqTimeWIB(rawTime) {
    if (rawTime === null || rawTime === undefined || rawTime === '') return null;
    var str = String(rawTime).trim();
    var digits = str.replace(/\D/g, '');
    if (digits.length < 3 || digits.length > 4) return null;
    var padded = digits.length === 3 ? '0' + digits : digits;
    var utcH = Number(padded.slice(0, 2));
    var utcM = Number(padded.slice(2, 4));
    if (Number.isNaN(utcH) || Number.isNaN(utcM) || utcH > 23 || utcM > 59) return null;

    var totalMinWib = (utcH * 60 + utcM + 420) % 1440;
    var wibH = Math.floor(totalMinWib / 60);
    var wibM = totalMinWib % 60;
    var wibStr = (wibH < 10 ? '0' : '') + wibH + ':' + (wibM < 10 ? '0' : '') + wibM;
    var utcStr = padded.slice(0, 2) + ':' + padded.slice(2, 4);
    var isNight = (wibH >= 18 || wibH < 6);

    return {
      wibHour: wibH,
      wibStr: wibStr,
      utcStr: utcStr,
      period: isNight ? 'night' : 'day',
      periodLabel: isNight ? 'Malam WIB (18.00-06.00)' : 'Siang WIB (06.00-18.00)'
    };
  }

  function findNearestPosko(lat, lng) {
    if (poskoItems.length === 0 || Number.isNaN(lat) || Number.isNaN(lng)) return null;
    var best = null;
    var minDist = Infinity;
    poskoItems.forEach(function (p) {
      var d = haversineKm(lat, lng, p.lat, p.lng);
      if (d < minDist) {
        minDist = d;
        best = p;
      }
    });
    return best ? { posko: best, distanceKm: minDist } : null;
  }

  function countHotspotsWithinRadius(lat, lng, radiusKm) {
    var count = 0;
    for (var i = 0; i < hotspotPoints.length; i++) {
      var hp = hotspotPoints[i];
      if (haversineKm(lat, lng, hp.lat, hp.lng) <= radiusKm) count += 1;
    }
    return count;
  }

  window.getDistrictSpatialHtml = function (feature) {
    if (!feature || !feature.properties) return '';
    var name = String(feature.properties.NAME_2 || '');
    var rec = districtByName[name.toLowerCase()];
    if (!rec) return '';

    var nearestText = rec.nearestPosko
      ? escapeHtml(rec.nearestPosko.posko.title) + ' (' + rec.nearestPosko.distanceKm.toFixed(1).replace('.', ',') + ' km)'
      : '-';

    return (
      '<div class="popup-nearest-box">' +
        '<span class="popup-nearest-label">Ringkasan Spasial</span>' +
        '<span class="popup-nearest-value">Peringkat #' + rec.rank + ' dari ' + districtItems.length + ' Wilayah (' + rec.sharePct.toFixed(1).replace('.', ',') + '% total Sumut)</span>' +
        '<span class="popup-nearest-sub">Posko Terdekat: ' + nearestText + '</span>' +
      '</div>'
    );
  };

  window.getHotspotNearestHtml = function (feature) {
    if (!feature || !feature.geometry || !Array.isArray(feature.geometry.coordinates)) return '';
    var lng = Number(feature.geometry.coordinates[0]);
    var lat = Number(feature.geometry.coordinates[1]);
    var nearest = findNearestPosko(lat, lng);
    var timeInfo = feature.properties ? parseAcqTimeWIB(feature.properties.ACQ_TIME) : null;

    var html = '';
    if (timeInfo) {
      html +=
        '<div class="popup-nearest-box">' +
          '<span class="popup-nearest-label">Waktu Lokal (WIB)</span>' +
          '<span class="popup-nearest-value">' + timeInfo.wibStr + ' WIB &middot; ' + timeInfo.periodLabel + '</span>' +
        '</div>';
    }
    if (nearest) {
      html +=
        '<div class="popup-nearest-box">' +
          '<span class="popup-nearest-label">Posko Mitigasi Terdekat</span>' +
          '<span class="popup-nearest-value">' + escapeHtml(nearest.posko.title) + ' (' + nearest.distanceKm.toFixed(1).replace('.', ',') + ' km)</span>' +
          '<button type="button" class="popup-nearest-btn" data-fly-posko="' + escapeHtml(nearest.posko.key) + '">Arahkan ke Posko</button>' +
        '</div>';
    }
    return html;
  };

  function updateMetricSummary() {
    var hotspotEl = document.getElementById('stat-hotspot-count');
    var poskoEl = document.getElementById('stat-posko-count');
    var tabPosko = document.getElementById('tab-count-posko');
    var tabWilayah = document.getElementById('tab-count-wilayah');

    if (typeof json_hotspot_sumut_2026_3 !== 'undefined' && Array.isArray(json_hotspot_sumut_2026_3.features)) {
      totalProvinceHotspots = json_hotspot_sumut_2026_3.features.length;
      if (hotspotEl) hotspotEl.textContent = formatNumberID(totalProvinceHotspots);
    }

    if (typeof json_posko_mitigasi_karhutla_4 !== 'undefined' && Array.isArray(json_posko_mitigasi_karhutla_4.features)) {
      var pLen = json_posko_mitigasi_karhutla_4.features.length;
      if (poskoEl) poskoEl.textContent = formatNumberID(pLen);
      if (tabPosko) tabPosko.textContent = String(pLen);
    }

    if (tabWilayah && typeof json_kerawanan_kabkota_sumut_1 !== 'undefined' && Array.isArray(json_kerawanan_kabkota_sumut_1.features)) {
      tabWilayah.textContent = String(json_kerawanan_kabkota_sumut_1.features.length);
    }
  }

  function collectDataRecords() {
    poskoItems = [];
    districtItems = [];
    districtByName = {};
    hotspotPoints = [];

    if (typeof layer_posko_mitigasi_karhutla_4 !== 'undefined') {
      var idx = 0;
      layer_posko_mitigasi_karhutla_4.eachLayer(function (layer) {
        if (!layer.feature || !layer.feature.properties || !layer.feature.geometry) return;
        idx += 1;
        var props = layer.feature.properties;
        var coords = layer.feature.geometry.coordinates || [];
        var nama = String(props.NAMA_POSKO || ('Posko Mitigasi ' + idx));
        var kab = String(props.KABUPATEN || 'Sumatera Utara');
        var strategi = String(props.STRATEGI || '-');
        var lng = Number(coords[0]);
        var lat = Number(coords[1]);

        var rec = {
          kind: 'posko',
          key: 'posko:' + nama,
          index: idx,
          color: CLUSTER_PALETTE[(idx - 1) % CLUSTER_PALETTE.length],
          title: nama,
          kabupaten: kab,
          strategi: strategi,
          lat: lat,
          lng: lng,
          count: 0,
          status: 'Siaga',
          within15: 0,
          within30: 0,
          catchmentCount: 0,
          layer: layer
        };
        poskoItems.push(rec);

        layer.on('click', function (e) {
          if (e && e.originalEvent) e.originalEvent._isFeatureClick = true;
          selectPoskoItem(rec, false);
        });
      });
    }

    if (typeof layer_hotspot_sumut_2026_3 !== 'undefined') {
      layer_hotspot_sumut_2026_3.eachLayer(function (layer) {
        if (!layer.feature || !layer.feature.properties || !layer.feature.geometry) return;
        var coords = layer.feature.geometry.coordinates || [];
        var lng = Number(coords[0]);
        var lat = Number(coords[1]);
        var props = layer.feature.properties;
        var parsedDate = parseAcqDate(props.ACQ_DATE);
        var timeInfo = parseAcqTimeWIB(props.ACQ_TIME);
        var brightness = Number(props.BRIGHTNESS || 320);
        var nearest = findNearestPosko(lat, lng);

        if (nearest && nearest.posko) {
          nearest.posko.catchmentCount += 1;
        }

        hotspotPoints.push({
          lat: lat,
          lng: lng,
          brightness: Number.isNaN(brightness) ? 320 : brightness,
          dateKey: parsedDate ? parsedDate.sortKey : null,
          dateLabel: parsedDate ? parsedDate.label : '',
          period: timeInfo ? timeInfo.period : 'day',
          nearestPosko: nearest ? nearest.posko : null,
          arcCoords: (nearest && nearest.posko) ? buildCurvedArcLatLngs([nearest.posko.lat, nearest.posko.lng], [lat, lng]) : null,
          layer: layer
        });

        layer.on('click', function (e) {
          if (e && e.originalEvent) e.originalEvent._isFeatureClick = true;
        });
      });
    }

    if (typeof layer_kerawanan_kabkota_sumut_1 !== 'undefined') {
      layer_kerawanan_kabkota_sumut_1.eachLayer(function (layer) {
        if (!layer.feature || !layer.feature.properties) return;
        var props = layer.feature.properties;
        var name = String(props.NAME_2 || 'Wilayah');
        var count = Number(props.JML_HOTSPO || 0);
        var status = String(props.STATUS_RWN || '-');
        var center = (typeof layer.getBounds === 'function' && layer.getBounds().isValid())
          ? layer.getBounds().getCenter()
          : null;
        var nearest = center ? findNearestPosko(center.lat, center.lng) : null;
        var sharePct = totalProvinceHotspots > 0 ? ((count / totalProvinceHotspots) * 100) : 0;

        var rec = {
          kind: 'wilayah',
          key: 'wilayah:' + name,
          title: name,
          kabupaten: name,
          count: Number.isNaN(count) ? 0 : count,
          status: status,
          slug: getStatusSlug(status),
          rank: 0,
          sharePct: sharePct,
          nearestPosko: nearest,
          layer: layer
        };
        districtItems.push(rec);
        districtByName[name.toLowerCase()] = rec;

        layer.on('click', function (e) {
          if (e && e.originalEvent) e.originalEvent._isFeatureClick = true;
          clearMapHighlights();
          var card = document.getElementById('map-detail-card');
          if (card) card.classList.remove('is-visible');
          activeItemKey = rec.key;
          applyDistrictSelection(layer);
          renderActiveTabList();
        });
      });

      var ranked = districtItems.slice().sort(function (a, b) {
        if (b.count !== a.count) return b.count - a.count;
        return a.title.localeCompare(b.title, 'id');
      });
      ranked.forEach(function (d, i) {
        d.rank = i + 1;
      });
    }

    poskoItems.forEach(function (p) {
      var matchedDist = findMatchingDistrict(p.kabupaten);
      if (matchedDist) {
        p.count = matchedDist.count;
        p.status = matchedDist.status;
      }
      p.within15 = countHotspotsWithinRadius(p.lat, p.lng, 15);
      p.within30 = countHotspotsWithinRadius(p.lat, p.lng, 30);
    });
  }

  /**
   * Build smooth quadratic Bezier arc coordinates between a Posko and a Hotspot.
   */
  function buildCurvedArcLatLngs(start, end) {
    var lat1 = start[0], lng1 = start[1];
    var lat2 = end[0], lng2 = end[1];
    var dLat = lat2 - lat1;
    var dLng = lng2 - lng1;
    var ctrlLat = (lat1 + lat2) / 2 - dLng * 0.14;
    var ctrlLng = (lng1 + lng2) / 2 + dLat * 0.14;
    var pts = [];
    var steps = 8;
    for (var t = 0; t <= steps; t++) {
      var u = t / steps;
      var inv = 1 - u;
      var lat = inv * inv * lat1 + 2 * inv * u * ctrlLat + u * u * lat2;
      var lng = inv * inv * lng1 + 2 * inv * u * ctrlLng + u * u * lng2;
      pts.push([lat, lng]);
    }
    return pts;
  }

  function findMatchingDistrict(kabName) {
    if (!kabName) return null;
    var clean = kabName.toLowerCase().replace(/^kabupaten\s+|^kab\.?\s+|^kota\s+/i, '').trim();
    if (districtByName[clean]) return districtByName[clean];
    var keys = Object.keys(districtByName);
    for (var i = 0; i < keys.length; i++) {
      if (keys[i].indexOf(clean) !== -1 || clean.indexOf(keys[i]) !== -1) {
        return districtByName[keys[i]];
      }
    }
    return null;
  }

  function filterAndSort(items, defaultSortHotspot) {
    var list = items.slice();
    if (searchQuery) {
      list = list.filter(function (item) {
        var hay = (item.title + ' ' + item.kabupaten + ' ' + item.status).toLowerCase();
        return hay.indexOf(searchQuery) !== -1;
      });
    }

    if (activeSortMode === 'hotspot' || (activeSortMode === 'default' && defaultSortHotspot)) {
      list.sort(function (a, b) {
        if (b.count !== a.count) return b.count - a.count;
        return a.title.localeCompare(b.title, 'id');
      });
    } else if (activeSortMode === 'name') {
      list.sort(function (a, b) {
        return a.title.localeCompare(b.title, 'id');
      });
    }
    return list;
  }

  function renderPoskoList() {
    var listEl = document.getElementById('posko-list');
    if (!listEl) return;

    var items = filterAndSort(poskoItems, false);
    if (items.length === 0) {
      listEl.innerHTML = '<div class="empty-list">Tidak ada posko yang cocok.</div>';
      return;
    }

    listEl.innerHTML = '';
    items.forEach(function (item) {
      var btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'list-card' + (activeItemKey === item.key ? ' is-active' : '');
      btn.innerHTML =
        '<div class="list-card-left">' +
          '<span class="item-avatar item-avatar--posko">' + POSKO_ICON_SVG + '</span>' +
          '<div class="item-text">' +
            '<span class="item-title"></span>' +
            '<span class="item-subtitle"></span>' +
          '</div>' +
        '</div>' +
        '<span class="item-trailing">' + CHEVRON_RIGHT_SVG + '</span>';

      btn.querySelector('.item-title').textContent = item.title;
      btn.querySelector('.item-subtitle').textContent =
        item.kabupaten + ' · Klaster ' + formatNumberID(item.catchmentCount) + ' titik';
      btn.addEventListener('click', function () {
        selectPoskoItem(item, true);
      });
      listEl.appendChild(btn);
    });
  }

  function renderWilayahList() {
    var listEl = document.getElementById('wilayah-list');
    if (!listEl) return;

    var items = filterAndSort(districtItems, true);
    if (items.length === 0) {
      listEl.innerHTML = '<div class="empty-list">Tidak ada wilayah yang cocok.</div>';
      return;
    }

    listEl.innerHTML = '';
    items.forEach(function (item) {
      var btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'list-card' + (activeItemKey === item.key ? ' is-active' : '');
      btn.innerHTML =
        '<div class="list-card-left">' +
          '<span class="item-avatar item-avatar--' + item.slug + '">' + formatNumberID(item.count) + '</span>' +
          '<div class="item-text">' +
            '<span class="item-title"></span>' +
            '<span class="item-subtitle"></span>' +
          '</div>' +
        '</div>' +
        '<span class="item-trailing">' + CHEVRON_RIGHT_SVG + '</span>';

      btn.querySelector('.item-title').textContent = item.title;
      btn.querySelector('.item-subtitle').textContent = formatNumberID(item.count) + ' Titik Panas · Peringkat #' + item.rank;
      btn.addEventListener('click', function () {
        selectDistrictItem(item);
      });
      listEl.appendChild(btn);
    });
  }

  function renderActiveTabList() {
    if (activeTab === 'posko') renderPoskoList();
    else if (activeTab === 'wilayah') renderWilayahList();
  }

  function getDefaultBorderColor() {
    return activeBasemapKey === 'terrain'
      ? 'rgba(30, 41, 59, 0.5)'
      : 'rgba(255, 255, 255, 0.36)';
  }

  function styleSingleDistrict(layer) {
    if (typeof layer_kerawanan_kabkota_sumut_1 === 'undefined' || !layer) return;
    layer_kerawanan_kabkota_sumut_1.resetStyle(layer);

    if (!selectedDistrictLayer) {
      layer.setStyle({
        color: getDefaultBorderColor(),
        weight: 1.0,
        opacity: 0.9,
        fillOpacity: currentOpacity
      });
      return;
    }

    if (layer === selectedDistrictLayer) {
      layer.setStyle({
        weight: 3.2,
        color: '#34d399',
        opacity: 1,
        fillOpacity: Math.min(0.88, currentOpacity + 0.25)
      });
      if (!L.Browser.ie && !L.Browser.opera && !L.Browser.edge) {
        layer.bringToFront();
      }
    } else {
      layer.setStyle({
        weight: 0.8,
        color: 'rgba(148, 163, 184, 0.28)',
        opacity: 0.4,
        fillOpacity: Math.min(0.14, currentOpacity * 0.28)
      });
    }
  }

  function applyDistrictSelection(targetLayer) {
    if (typeof layer_kerawanan_kabkota_sumut_1 === 'undefined') return;
    selectedDistrictLayer = targetLayer;
    layer_kerawanan_kabkota_sumut_1.eachLayer(function (layer) {
      styleSingleDistrict(layer);
    });
  }

  function clearDistrictSelection() {
    selectedDistrictLayer = null;
    if (typeof layer_kerawanan_kabkota_sumut_1 === 'undefined') return;
    layer_kerawanan_kabkota_sumut_1.eachLayer(function (layer) {
      styleSingleDistrict(layer);
    });
  }

  function updatePoskoActiveMarkerStyles() {
    poskoItems.forEach(function (p) {
      var el = typeof p.layer.getElement === 'function' ? p.layer.getElement() : null;
      if (!el) return;
      var pin = el.querySelector('.posko-pin-wrap');
      if (pin) pin.classList.toggle('is-active-pin', activePoskoKey === p.key);
    });
  }

  function clearMapHighlights() {
    if (radarLayerGroup) radarLayerGroup.clearLayers();
    activePoskoKey = null;
    updatePoskoActiveMarkerStyles();
    renderSpiderCatchment();
  }

  function showPoskoRadarHighlight(latlng) {
    if (typeof map === 'undefined' || !latlng) return null;
    if (!radarLayerGroup) {
      radarLayerGroup = L.layerGroup().addTo(map);
    }
    radarLayerGroup.clearLayers();

    var ring30 = L.circle(latlng, {
      radius: 30000,
      color: '#34d399',
      weight: 1.3,
      opacity: 0.72,
      dashArray: '6 6',
      fillColor: '#34d399',
      fillOpacity: 0.04,
      interactive: false
    }).addTo(radarLayerGroup);

    L.circle(latlng, {
      radius: 15000,
      color: '#34d399',
      weight: 1.5,
      opacity: 0.85,
      dashArray: '3 4',
      fillColor: '#34d399',
      fillOpacity: 0.08,
      interactive: false
    }).addTo(radarLayerGroup);

    var pulseIcon = L.divIcon({
      className: '',
      html: '<div class="posko-pulse-ring"></div>',
      iconSize: [38, 38],
      iconAnchor: [19, 19]
    });
    L.marker(latlng, {
      icon: pulseIcon,
      interactive: false,
      zIndexOffset: 900
    }).addTo(radarLayerGroup);

    var bounds30 = ring30.getBounds();
    if (bounds30 && bounds30.isValid()) {
      var labelPos = L.latLng(bounds30.getNorth(), latlng.lng);
      var rangeBadge = L.divIcon({
        className: '',
        html: '<span class="radar-range-badge">Radar 30 km</span>',
        iconSize: [80, 20],
        iconAnchor: [40, 10]
      });
      L.marker(labelPos, {
        icon: rangeBadge,
        interactive: false
      }).addTo(radarLayerGroup);
    }

    return ring30;
  }

  /* ========================================================================
     1. Spider Catchment Lines (Canvas-Rendered Curved Arcs)
     ======================================================================== */
  function ensureSpiderLayer() {
    if (typeof map === 'undefined' || spiderLayerGroup) return;
    if (!map.getPane('pane_spider_catchment')) {
      map.createPane('pane_spider_catchment');
      map.getPane('pane_spider_catchment').style.zIndex = 402;
      map.getPane('pane_spider_catchment').style.pointerEvents = 'none';
    }
    spiderCanvasRenderer = L.canvas({ pane: 'pane_spider_catchment', padding: 0.5 });
    spiderLayerGroup = L.layerGroup().addTo(map);
  }

  function renderSpiderCatchment() {
    if (typeof map === 'undefined') return;
    ensureSpiderLayer();
    if (!spiderLayerGroup) return;

    spiderLayerGroup.clearLayers();

    if (!showAllSpiders && !activePoskoKey) return;

    for (var i = 0; i < hotspotPoints.length; i++) {
      var hp = hotspotPoints[i];
      if (!hp.nearestPosko || !hp.arcCoords) continue;
      if (!isHotspotVisible(hp)) continue;

      var belongsToActive = (activePoskoKey && hp.nearestPosko.key === activePoskoKey);
      if (!showAllSpiders && !belongsToActive) continue;

      var lineColor = belongsToActive ? '#34d399' : hp.nearestPosko.color;
      var lineOpacity = belongsToActive ? 0.52 : 0.24;
      var lineWeight = belongsToActive ? 1.15 : 0.85;

      L.polyline(hp.arcCoords, {
        renderer: spiderCanvasRenderer,
        color: lineColor,
        weight: lineWeight,
        opacity: lineOpacity,
        interactive: false
      }).addTo(spiderLayerGroup);
    }
  }

  /* ========================================================================
     2. Thermal Density Heatmap Canvas Layer (Weighted by BRIGHTNESS Kelvin)
     ======================================================================== */
  function buildThermalLUT() {
    var lut = new Uint8ClampedArray(256 * 4);
    var c = document.createElement('canvas');
    c.width = 256;
    c.height = 1;
    var ctx = c.getContext('2d');
    var grad = ctx.createLinearGradient(0, 0, 256, 0);
    grad.addColorStop(0.0, 'rgba(0, 0, 0, 0)');
    grad.addColorStop(0.22, 'rgba(245, 158, 11, 0.55)');
    grad.addColorStop(0.50, 'rgba(234, 88, 12, 0.78)');
    grad.addColorStop(0.76, 'rgba(220, 38, 38, 0.90)');
    grad.addColorStop(1.0, 'rgba(254, 240, 138, 0.98)');
    ctx.fillStyle = grad;
    ctx.fillRect(0, 0, 256, 1);
    var imgData = ctx.getImageData(0, 0, 256, 1).data;
    lut.set(imgData);
    return lut;
  }

  function setupThermalHeatmapCanvas() {
    if (typeof map === 'undefined') return;
    if (!map.getPane('pane_thermal_heatmap')) {
      map.createPane('pane_thermal_heatmap');
      map.getPane('pane_thermal_heatmap').style.zIndex = 402;
      map.getPane('pane_thermal_heatmap').style.pointerEvents = 'none';
    }
    thermalLUT = buildThermalLUT();
    thermalCanvas = document.createElement('canvas');
    thermalCanvas.className = 'thermal-heatmap-canvas';
    thermalOffscreen = document.createElement('canvas');
    map.getPane('pane_thermal_heatmap').appendChild(thermalCanvas);

    map.on('moveend zoomend resize', renderThermalHeatmap);
  }

  function renderThermalHeatmap() {
    if (typeof map === 'undefined' || !thermalCanvas || !thermalOffscreen || !thermalLUT) return;

    var isHotspotLayerOn = (typeof layer_hotspot_sumut_2026_3 !== 'undefined') ? map.hasLayer(layer_hotspot_sumut_2026_3) : true;
    var showHeat = isHotspotLayerOn && (hotspotDisplayMode === 'heatmap' || hotspotDisplayMode === 'both');

    if (!showHeat) {
      thermalCanvas.style.display = 'none';
      return;
    }

    var size = map.getSize();
    var w = Math.max(1, size.x);
    var h = Math.max(1, size.y);

    thermalCanvas.style.display = 'block';
    if (thermalCanvas.width !== w || thermalCanvas.height !== h) {
      thermalCanvas.width = w;
      thermalCanvas.height = h;
      thermalOffscreen.width = w;
      thermalOffscreen.height = h;
    }

    // Align canvas inside pane to map container origin
    var topLeft = map.containerPointToLayerPoint([0, 0]);
    L.DomUtil.setPosition(thermalCanvas, topLeft);

    var offCtx = thermalOffscreen.getContext('2d');
    var outCtx = thermalCanvas.getContext('2d');
    offCtx.clearRect(0, 0, w, h);
    outCtx.clearRect(0, 0, w, h);

    var zoom = map.getZoom();
    var radius = Math.max(12, Math.min(30, 8 + zoom * 1.9));

    for (var i = 0; i < hotspotPoints.length; i++) {
      var hp = hotspotPoints[i];
      if (!isHotspotVisible(hp)) continue;

      var pt = map.latLngToContainerPoint([hp.lat, hp.lng]);
      if (pt.x < -radius || pt.y < -radius || pt.x > w + radius || pt.y > h + radius) continue;

      // Normalize BRIGHTNESS (~300K..375K) into alpha intensity
      var norm = Math.max(0.28, Math.min(0.92, (hp.brightness - 295) / 75));
      var grad = offCtx.createRadialGradient(pt.x, pt.y, 0, pt.x, pt.y, radius);
      grad.addColorStop(0, 'rgba(0, 0, 0, ' + (norm * 0.48).toFixed(3) + ')');
      grad.addColorStop(1, 'rgba(0, 0, 0, 0)');
      offCtx.fillStyle = grad;
      offCtx.beginPath();
      offCtx.arc(pt.x, pt.y, radius, 0, Math.PI * 2);
      offCtx.fill();
    }

    var img = offCtx.getImageData(0, 0, w, h);
    var data = img.data;
    for (var p = 0; p < data.length; p += 4) {
      var alpha = data[p + 3];
      if (alpha > 0) {
        var idx = alpha * 4;
        data[p] = thermalLUT[idx];
        data[p + 1] = thermalLUT[idx + 1];
        data[p + 2] = thermalLUT[idx + 2];
        data[p + 3] = Math.min(220, thermalLUT[idx + 3]);
      }
    }
    outCtx.putImageData(img, 0, 0);
  }

  /* ========================================================================
     3. Hotspot Visibility (Timeline ACQ_DATE + Day/Night WIB + Display Mode)
     ======================================================================== */
  function isHotspotVisible(hp) {
    var showAllDates = (timelineIndex < 0 || timelineIndex >= timelineDates.length);
    var cutoffKey = showAllDates ? null : timelineDates[timelineIndex].key;
    var dateOk = showAllDates || !hp.dateKey || hp.dateKey <= cutoffKey;
    var periodOk = (activeDayNightFilter === 'all') || (hp.period === activeDayNightFilter);
    return dateOk && periodOk;
  }

  function applyHotspotFilters() {
    var showAllDates = (timelineIndex < 0 || timelineIndex >= timelineDates.length);
    var showPoints = (hotspotDisplayMode === 'points' || hotspotDisplayMode === 'both');

    var visibleCount = 0;
    for (var i = 0; i < hotspotPoints.length; i++) {
      var hp = hotspotPoints[i];
      var matchFilter = isHotspotVisible(hp);
      if (matchFilter) visibleCount += 1;

      var drawDot = matchFilter && showPoints;
      if (typeof hp.layer.setStyle === 'function') {
        hp.layer.setStyle({
          opacity: drawDot ? 1 : 0,
          fillOpacity: drawDot ? 1 : 0
        });
      }
      var el = typeof hp.layer.getElement === 'function' ? hp.layer.getElement() : null;
      if (el) el.style.pointerEvents = drawDot ? 'auto' : 'none';
    }

    var dateReadout = document.getElementById('timeline-date-readout');
    var countBadge = document.getElementById('timeline-count-badge');
    var allBtn = document.getElementById('timeline-all-btn');
    var slider = document.getElementById('timeline-slider');
    var statEl = document.getElementById('stat-hotspot-count');

    if (showAllDates) {
      if (dateReadout) {
        var spanText = timelineDates.length > 1
          ? timelineDates[0].label + ' - ' + timelineDates[timelineDates.length - 1].label
          : 'Semua Periode 2026';
        dateReadout.textContent = spanText;
      }
      if (allBtn) allBtn.classList.add('is-active');
      if (slider && timelineDates.length > 0) slider.value = String(timelineDates.length - 1);
    } else {
      if (dateReadout) dateReadout.textContent = 's.d. ' + timelineDates[timelineIndex].label;
      if (allBtn) allBtn.classList.remove('is-active');
      if (slider) slider.value = String(timelineIndex);
    }

    if (countBadge) countBadge.textContent = formatNumberID(visibleCount) + ' titik';
    if (statEl) statEl.textContent = formatNumberID(visibleCount);

    updateSparklineHighlight(showAllDates ? timelineDates.length - 1 : timelineIndex);
    renderThermalHeatmap();
    renderSpiderCatchment();
  }

  function selectPoskoItem(item, shouldFly) {
    if (typeof map === 'undefined' || !item) return;

    clearDistrictSelection();
    activeItemKey = item.key;
    activePoskoKey = item.key;
    updatePoskoActiveMarkerStyles();
    renderActiveTabList();

    if (typeof layer_posko_mitigasi_karhutla_4 !== 'undefined' && !map.hasLayer(layer_posko_mitigasi_karhutla_4)) {
      map.addLayer(layer_posko_mitigasi_karhutla_4);
      var chkPosko = document.getElementById('chk-layer-posko');
      if (chkPosko) chkPosko.checked = true;
    }

    var latlng = L.latLng(item.lat, item.lng);
    showDetailCardForPosko(item);
    var ring30 = showPoskoRadarHighlight(latlng);
    renderSpiderCatchment();

    setTimeout(function () {
      if (typeof map !== 'undefined') map.closePopup();
    }, 0);

    if (shouldFly !== false) {
      if (ring30 && typeof ring30.getBounds === 'function') {
        var isDockOpen = !document.body.classList.contains('dock-collapsed') && window.innerWidth > 1024;
        map.flyToBounds(ring30.getBounds(), {
          paddingTopLeft: [isDockOpen ? 390 : 32, 48],
          paddingBottomRight: [40, 130],
          duration: 1.0,
          maxZoom: 10
        });
      } else {
        map.flyTo(latlng, 10, { duration: 1.0 });
      }
    } else {
      map.panTo(latlng, { animate: true, duration: 0.45 });
    }

    if (window.innerWidth <= 768) {
      document.body.classList.add('dock-collapsed');
    }
  }

  function selectDistrictItem(item) {
    if (typeof map === 'undefined' || !item || !item.layer) return;

    activeItemKey = item.key;
    clearMapHighlights();
    renderActiveTabList();
    map.closePopup();

    if (typeof layer_kerawanan_kabkota_sumut_1 !== 'undefined' && !map.hasLayer(layer_kerawanan_kabkota_sumut_1)) {
      map.addLayer(layer_kerawanan_kabkota_sumut_1);
      var chkKerawanan = document.getElementById('chk-layer-kerawanan');
      if (chkKerawanan) chkKerawanan.checked = true;
    }

    applyDistrictSelection(item.layer);
    showDetailCardForDistrict(item);

    var bounds = typeof item.layer.getBounds === 'function' ? item.layer.getBounds() : null;
    if (bounds && bounds.isValid()) {
      var isDockOpen = !document.body.classList.contains('dock-collapsed') && window.innerWidth > 1024;
      map.flyToBounds(bounds, {
        paddingTopLeft: [isDockOpen ? 390 : 32, 48],
        paddingBottomRight: [40, 130],
        duration: 0.9,
        maxZoom: 10
      });
    }

    if (window.innerWidth <= 768) {
      document.body.classList.add('dock-collapsed');
    }
  }

  function showDetailCardForPosko(item) {
    var card = document.getElementById('map-detail-card');
    if (!card) return;

    currentDetailTarget = item;
    var coordStr = (!Number.isNaN(item.lat) && !Number.isNaN(item.lng))
      ? item.lat.toFixed(3) + ', ' + item.lng.toFixed(3)
      : '-';

    card.innerHTML =
      '<div class="detail-card-head">' +
        '<div class="detail-card-identity">' +
          '<span class="detail-avatar detail-avatar--mint">' + POSKO_ICON_SVG + '</span>' +
          '<div class="detail-title-wrap">' +
            '<h3 class="detail-title"></h3>' +
            '<p class="detail-subtitle"></p>' +
          '</div>' +
        '</div>' +
        '<button type="button" class="detail-close-btn" id="btn-close-detail" aria-label="Tutup kartu detail">' +
          CLOSE_ICON_SVG +
        '</button>' +
      '</div>' +
      '<div class="detail-meta-strip">' +
        '<div class="detail-meta-cell">' +
          '<span class="detail-meta-label">Koordinat</span>' +
          '<span class="detail-meta-value">' + coordStr + '</span>' +
        '</div>' +
        '<div class="detail-meta-cell">' +
          '<span class="detail-meta-label">Radius 30 km</span>' +
          '<span class="detail-meta-value detail-meta-value--mint">' + formatNumberID(item.within30) + ' titik</span>' +
        '</div>' +
        '<div class="detail-meta-cell">' +
          '<span class="detail-meta-label">Status Kab.</span>' +
          '<span class="detail-meta-value">' + item.status + '</span>' +
        '</div>' +
      '</div>' +
      '<div class="detail-radar-banner">' +
        '<span>Beban Klaster Terdekat</span>' +
        '<span class="detail-radar-val">' + formatNumberID(item.catchmentCount) + ' dari ' + formatNumberID(totalProvinceHotspots) + ' titik</span>' +
      '</div>' +
      '<span class="detail-desc-label">Strategi Mitigasi</span>' +
      '<p class="detail-desc-text"></p>' +
      '<div class="detail-actions">' +
        '<button type="button" class="detail-primary-btn" id="btn-detail-zoom">Zoom Lebih Dekat</button>' +
        '<button type="button" class="detail-secondary-btn" id="btn-detail-reset">Reset</button>' +
      '</div>';

    card.querySelector('.detail-title').textContent = item.title;
    card.querySelector('.detail-subtitle').textContent = item.kabupaten + ' · Posko Siaga & Mitigasi';
    card.querySelector('.detail-desc-text').textContent = item.strategi;

    card.classList.add('is-visible');
    bindDetailCardActions();
  }

  function showDetailCardForDistrict(item) {
    var card = document.getElementById('map-detail-card');
    if (!card) return;

    currentDetailTarget = item;
    var nearestText = item.nearestPosko
      ? (item.nearestPosko.posko.title + ' (' + item.nearestPosko.distanceKm.toFixed(1).replace('.', ',') + ' km)')
      : '-';

    card.innerHTML =
      '<div class="detail-card-head">' +
        '<div class="detail-card-identity">' +
          '<span class="detail-avatar">' + formatNumberID(item.count) + '</span>' +
          '<div class="detail-title-wrap">' +
            '<h3 class="detail-title"></h3>' +
            '<p class="detail-subtitle">Peringkat #' + item.rank + ' dari ' + districtItems.length + ' Wilayah</p>' +
          '</div>' +
        '</div>' +
        '<button type="button" class="detail-close-btn" id="btn-close-detail" aria-label="Tutup kartu detail">' +
          CLOSE_ICON_SVG +
        '</button>' +
      '</div>' +
      '<div class="detail-meta-strip">' +
        '<div class="detail-meta-cell">' +
          '<span class="detail-meta-label">Titik Panas</span>' +
          '<span class="detail-meta-value detail-meta-value--mint">' + formatNumberID(item.count) + ' titik</span>' +
        '</div>' +
        '<div class="detail-meta-cell">' +
          '<span class="detail-meta-label">Kontribusi</span>' +
          '<span class="detail-meta-value">' + item.sharePct.toFixed(1).replace('.', ',') + '%</span>' +
        '</div>' +
        '<div class="detail-meta-cell">' +
          '<span class="detail-meta-label">Kerawanan</span>' +
          '<span class="detail-meta-value">' + item.status + '</span>' +
        '</div>' +
      '</div>' +
      '<div class="detail-radar-banner">' +
        '<span>Posko Terdekat</span>' +
        '<span class="detail-radar-val">' + nearestText + '</span>' +
      '</div>' +
      '<span class="detail-desc-label">Mode Fokus Wilayah Aktif</span>' +
      '<p class="detail-desc-text">Batas wilayah disorot untuk analisis fokus. Klik wilayah lain atau tekan Reset untuk melihat seluruh Sumatera Utara.</p>' +
      '<div class="detail-actions">' +
        '<button type="button" class="detail-primary-btn" id="btn-detail-zoom">' + (item.nearestPosko ? 'Ke Posko Terdekat' : 'Fokus Wilayah') + '</button>' +
        '<button type="button" class="detail-secondary-btn" id="btn-detail-reset">Reset</button>' +
      '</div>';

    card.querySelector('.detail-title').textContent = item.title;
    card.classList.add('is-visible');
    bindDetailCardActions();
  }

  function hideDetailCard() {
    var card = document.getElementById('map-detail-card');
    if (card) card.classList.remove('is-visible');
    clearMapHighlights();
    clearDistrictSelection();
    activeItemKey = null;
    currentDetailTarget = null;
    renderActiveTabList();
  }

  function bindDetailCardActions() {
    var closeBtn = document.getElementById('btn-close-detail');
    var zoomBtn = document.getElementById('btn-detail-zoom');
    var resetBtn = document.getElementById('btn-detail-reset');

    if (closeBtn) closeBtn.addEventListener('click', hideDetailCard);

    if (zoomBtn) {
      zoomBtn.addEventListener('click', function () {
        if (!currentDetailTarget || typeof map === 'undefined') return;
        if (currentDetailTarget.kind === 'posko') {
          map.flyTo([currentDetailTarget.lat, currentDetailTarget.lng], 12, { duration: 0.8 });
        } else if (currentDetailTarget.nearestPosko) {
          selectPoskoItem(currentDetailTarget.nearestPosko.posko, true);
        } else if (currentDetailTarget.layer && typeof currentDetailTarget.layer.getBounds === 'function') {
          map.flyToBounds(currentDetailTarget.layer.getBounds(), { padding: [30, 30], maxZoom: 11, duration: 0.8 });
        }
      });
    }

    if (resetBtn) {
      resetBtn.addEventListener('click', function () {
        hideDetailCard();
        fitNorthSumatraBounds(true);
      });
    }
  }

  function fitNorthSumatraBounds(animate) {
    if (typeof map === 'undefined') return;

    var bounds = null;
    if (typeof layer_kerawanan_kabkota_sumut_1 !== 'undefined' && typeof layer_kerawanan_kabkota_sumut_1.getBounds === 'function') {
      bounds = layer_kerawanan_kabkota_sumut_1.getBounds();
    }

    if (bounds && bounds.isValid()) {
      var isDockOpen = !document.body.classList.contains('dock-collapsed') && window.innerWidth > 1024;
      var opts = {
        paddingTopLeft: [isDockOpen ? 390 : 32, 48],
        paddingBottomRight: [48, 120],
        maxZoom: 9
      };
      if (animate) {
        opts.duration = 0.85;
        map.flyToBounds(bounds, opts);
      } else {
        map.fitBounds(bounds, opts);
      }
    } else {
      map.setView([2.15, 99.15], 7);
    }
  }

  function applyChoroplethOpacity(opacityVal) {
    currentOpacity = opacityVal;
    if (typeof layer_kerawanan_kabkota_sumut_1 === 'undefined') return;
    layer_kerawanan_kabkota_sumut_1.eachLayer(function (layer) {
      styleSingleDistrict(layer);
    });
  }

  function attachDistrictHoverEffects() {
    if (typeof layer_kerawanan_kabkota_sumut_1 === 'undefined') return;

    layer_kerawanan_kabkota_sumut_1.eachLayer(function (layer) {
      layer.on('mouseover', function () {
        if (selectedDistrictLayer === layer) {
          layer.setStyle({ weight: 3.6, color: '#6ee7b7', opacity: 1 });
        } else if (selectedDistrictLayer) {
          layer.setStyle({
            weight: 1.6,
            color: '#e4e4e7',
            opacity: 0.85,
            fillOpacity: Math.max(0.32, currentOpacity * 0.65)
          });
        } else {
          layer.setStyle({
            weight: 2.2,
            color: '#34d399',
            opacity: 1,
            fillOpacity: Math.min(0.85, currentOpacity + 0.16)
          });
        }
        if (!L.Browser.ie && !L.Browser.opera && !L.Browser.edge) {
          layer.bringToFront();
        }
      });

      layer.on('mouseout', function () {
        styleSingleDistrict(layer);
      });
    });
  }

  function attachPoskoHoverTooltips() {
    if (typeof layer_posko_mitigasi_karhutla_4 === 'undefined') return;
    layer_posko_mitigasi_karhutla_4.eachLayer(function (layer) {
      if (layer.feature && layer.feature.properties && layer.feature.properties.NAMA_POSKO) {
        layer.bindTooltip(layer.feature.properties.NAMA_POSKO, {
          direction: 'top',
          offset: [0, -14],
          opacity: 0.96
        });
      }
    });
  }

  function buildTimelineData() {
    var countsByKey = {};
    var labelsByKey = {};

    hotspotPoints.forEach(function (hp) {
      if (!hp.dateKey) return;
      countsByKey[hp.dateKey] = (countsByKey[hp.dateKey] || 0) + 1;
      labelsByKey[hp.dateKey] = hp.dateLabel;
    });

    var keys = Object.keys(countsByKey).sort();
    timelineDates = keys.map(function (k) {
      return { key: k, label: labelsByKey[k], count: countsByKey[k] };
    });
  }

  function updateSparklineHighlight(activeDateIdx) {
    var bars = document.querySelectorAll('.spark-bar');
    if (!bars.length || timelineDates.length === 0) return;
    var progressRatio = (activeDateIdx + 1) / timelineDates.length;
    var activeBarCutoff = Math.ceil(progressRatio * bars.length);

    bars.forEach(function (bar, i) {
      bar.classList.toggle('is-filled', i < activeBarCutoff);
    });
  }

  function stopTimelinePlayback() {
    isTimelinePlaying = false;
    if (timelineTimer) {
      clearInterval(timelineTimer);
      timelineTimer = null;
    }
    var playBtn = document.getElementById('timeline-play-btn');
    if (playBtn) {
      playBtn.classList.remove('is-playing');
      playBtn.innerHTML = PLAY_ICON_SVG;
      playBtn.setAttribute('aria-label', 'Putar kronologi titik panas');
    }
  }

  function startTimelinePlayback() {
    if (timelineDates.length <= 1) return;
    isTimelinePlaying = true;

    var playBtn = document.getElementById('timeline-play-btn');
    if (playBtn) {
      playBtn.classList.add('is-playing');
      playBtn.innerHTML = PAUSE_ICON_SVG;
      playBtn.setAttribute('aria-label', 'Jeda kronologi titik panas');
    }

    if (timelineIndex < 0 || timelineIndex >= timelineDates.length - 1) {
      timelineIndex = 0;
      applyHotspotFilters();
    }

    var stepMs = Math.max(70, Math.min(260, Math.round(4500 / timelineDates.length)));
    timelineTimer = setInterval(function () {
      if (timelineIndex >= timelineDates.length - 1) {
        stopTimelinePlayback();
        return;
      }
      timelineIndex += 1;
      applyHotspotFilters();
    }, stepMs);
  }

  function setupTimelineDock() {
    buildTimelineData();
    var dock = document.getElementById('timeline-dock');
    if (!dock) return;

    var slider = document.getElementById('timeline-slider');
    var playBtn = document.getElementById('timeline-play-btn');
    var allBtn = document.getElementById('timeline-all-btn');
    var sparkEl = document.getElementById('timeline-sparkline');
    var trackWrap = dock.querySelector('.timeline-track-wrap');

    if (timelineDates.length <= 1) {
      if (trackWrap) trackWrap.style.display = 'none';
      if (playBtn) playBtn.style.display = 'none';
    } else {
      if (slider) {
        slider.min = '0';
        slider.max = String(timelineDates.length - 1);
        slider.value = String(timelineDates.length - 1);
        slider.addEventListener('input', function () {
          stopTimelinePlayback();
          timelineIndex = Number(slider.value);
          applyHotspotFilters();
        });
      }

      if (sparkEl) {
        sparkEl.innerHTML = '';
        var binCount = Math.min(36, timelineDates.length);
        var bins = new Array(binCount).fill(0);
        timelineDates.forEach(function (d, i) {
          var binIdx = Math.min(binCount - 1, Math.floor((i / timelineDates.length) * binCount));
          bins[binIdx] += d.count;
        });
        var maxBin = Math.max.apply(null, bins) || 1;
        bins.forEach(function (val) {
          var bar = document.createElement('span');
          bar.className = 'spark-bar is-filled';
          var hPct = Math.max(12, Math.round((val / maxBin) * 100));
          bar.style.height = hPct + '%';
          sparkEl.appendChild(bar);
        });
      }

      if (playBtn) {
        playBtn.addEventListener('click', function () {
          if (isTimelinePlaying) stopTimelinePlayback();
          else startTimelinePlayback();
        });
      }

      if (allBtn) {
        allBtn.addEventListener('click', function () {
          stopTimelinePlayback();
          timelineIndex = -1;
          applyHotspotFilters();
        });
      }
    }

    // Day / Night WIB Filter Buttons
    document.querySelectorAll('[data-daynight]').forEach(function (btn) {
      btn.addEventListener('click', function () {
        activeDayNightFilter = btn.getAttribute('data-daynight') || 'all';
        document.querySelectorAll('[data-daynight]').forEach(function (b) {
          b.classList.toggle('is-active', b === btn);
        });
        applyHotspotFilters();
      });
    });

    L.DomEvent.disableClickPropagation(dock);
    applyHotspotFilters();
  }

  function switchBasemap(key) {
    if (typeof map === 'undefined' || typeof window.BASEMAPS === 'undefined' || !window.BASEMAPS[key]) return;

    activeBasemapKey = key;

    Object.keys(window.BASEMAPS).forEach(function (k) {
      var lyr = window.BASEMAPS[k];
      if (k !== key && map.hasLayer(lyr)) map.removeLayer(lyr);
    });

    if (!map.hasLayer(window.BASEMAPS[key])) map.addLayer(window.BASEMAPS[key]);

    document.body.classList.toggle('map-light-basemap', key === 'terrain');

    document.querySelectorAll('[data-basemap]').forEach(function (btn) {
      btn.classList.toggle('is-active', btn.getAttribute('data-basemap') === key);
    });

    if (typeof layer_kerawanan_kabkota_sumut_1 !== 'undefined') {
      layer_kerawanan_kabkota_sumut_1.eachLayer(function (layer) {
        styleSingleDistrict(layer);
      });
    }
  }

  function setupCustomLayerControls() {
    var layerMappings = [
      { id: 'chk-layer-posko', layer: typeof layer_posko_mitigasi_karhutla_4 !== 'undefined' ? layer_posko_mitigasi_karhutla_4 : null },
      { id: 'chk-layer-hotspot', layer: typeof layer_hotspot_sumut_2026_3 !== 'undefined' ? layer_hotspot_sumut_2026_3 : null },
      { id: 'chk-layer-zona', layer: typeof layer_zona_bahaya_hotspot_2 !== 'undefined' ? layer_zona_bahaya_hotspot_2 : null },
      { id: 'chk-layer-kerawanan', layer: typeof layer_kerawanan_kabkota_sumut_1 !== 'undefined' ? layer_kerawanan_kabkota_sumut_1 : null }
    ];

    layerMappings.forEach(function (item) {
      var chk = document.getElementById(item.id);
      if (!chk || !item.layer || typeof map === 'undefined') return;
      chk.checked = map.hasLayer(item.layer);
      chk.addEventListener('change', function () {
        if (chk.checked) {
          if (!map.hasLayer(item.layer)) map.addLayer(item.layer);
        } else {
          if (map.hasLayer(item.layer)) map.removeLayer(item.layer);
        }
        if (item.id === 'chk-layer-hotspot') {
          renderThermalHeatmap();
        }
      });
    });

    // Spider Catchment Layer Toggle
    var chkSpider = document.getElementById('chk-layer-spider');
    if (chkSpider) {
      chkSpider.checked = showAllSpiders;
      chkSpider.addEventListener('change', function () {
        showAllSpiders = chkSpider.checked;
        renderSpiderCatchment();
      });
    }

    // Hotspot Render Mode (Titik | Heatmap | Gabungan)
    document.querySelectorAll('[data-hotspot-mode]').forEach(function (btn) {
      btn.addEventListener('click', function () {
        hotspotDisplayMode = btn.getAttribute('data-hotspot-mode') || 'points';
        document.querySelectorAll('[data-hotspot-mode]').forEach(function (b) {
          b.classList.toggle('is-active', b === btn);
        });
        if (typeof layer_hotspot_sumut_2026_3 !== 'undefined' && typeof map !== 'undefined' && !map.hasLayer(layer_hotspot_sumut_2026_3)) {
          map.addLayer(layer_hotspot_sumut_2026_3);
          var chkHotspot = document.getElementById('chk-layer-hotspot');
          if (chkHotspot) chkHotspot.checked = true;
        }
        applyHotspotFilters();
      });
    });

    var slider = document.getElementById('kerawanan-opacity-slider');
    var readout = document.getElementById('opacity-readout');
    if (slider && readout) {
      slider.value = String(Math.round(currentOpacity * 100));
      readout.textContent = slider.value + '%';
      slider.addEventListener('input', function () {
        var pct = Number(slider.value);
        readout.textContent = pct + '%';
        applyChoroplethOpacity(pct / 100);
      });
    }

    document.querySelectorAll('[data-basemap]').forEach(function (btn) {
      btn.addEventListener('click', function () {
        switchBasemap(btn.getAttribute('data-basemap'));
      });
    });

    var legendBtn = document.getElementById('btn-legend-popover');
    var legendCard = document.getElementById('legend-popover-card');
    if (legendBtn && legendCard) {
      legendBtn.addEventListener('click', function (e) {
        e.stopPropagation();
        var isOpen = legendCard.classList.toggle('is-open');
        legendBtn.classList.toggle('is-active', isOpen);
      });
      document.addEventListener('click', function (e) {
        if (!legendCard.contains(e.target) && e.target !== legendBtn) {
          legendCard.classList.remove('is-open');
          legendBtn.classList.remove('is-active');
        }
      });
    }
  }

  function setupDockInteractions() {
    var toggleBtn = document.getElementById('btn-toggle-dock');
    var toggleText = document.getElementById('btn-toggle-dock-text');
    var resetBtn = document.getElementById('btn-reset-map');

    function syncToggleLabel() {
      var collapsed = document.body.classList.contains('dock-collapsed');
      if (toggleText) toggleText.textContent = collapsed ? 'Buka' : 'Tutup';
      if (toggleBtn) toggleBtn.setAttribute('aria-expanded', String(!collapsed));
    }

    if (toggleBtn) {
      toggleBtn.addEventListener('click', function () {
        document.body.classList.toggle('dock-collapsed');
        syncToggleLabel();
      });
    }

    var tabs = document.querySelectorAll('.dock-tab');
    var panes = document.querySelectorAll('.tab-pane');
    tabs.forEach(function (tab) {
      tab.addEventListener('click', function () {
        activeTab = tab.getAttribute('data-tab-target');
        tabs.forEach(function (t) {
          t.classList.remove('is-active');
          t.setAttribute('aria-selected', 'false');
        });
        panes.forEach(function (p) {
          p.classList.remove('is-active');
        });
        tab.classList.add('is-active');
        tab.setAttribute('aria-selected', 'true');
        var targetPane = document.getElementById('pane-' + activeTab);
        if (targetPane) targetPane.classList.add('is-active');
        renderActiveTabList();
      });
    });

    var searchPosko = document.getElementById('search-posko');
    var clearPosko = document.getElementById('clear-posko');
    var searchWilayah = document.getElementById('search-wilayah');
    var clearWilayah = document.getElementById('clear-wilayah');

    function bindSearch(inputEl, clearEl) {
      if (!inputEl) return;
      inputEl.addEventListener('input', function () {
        searchQuery = inputEl.value.trim().toLowerCase();
        if (searchPosko && searchPosko !== inputEl) searchPosko.value = inputEl.value;
        if (searchWilayah && searchWilayah !== inputEl) searchWilayah.value = inputEl.value;
        if (clearPosko) clearPosko.classList.toggle('is-visible', searchQuery.length > 0);
        if (clearWilayah) clearWilayah.classList.toggle('is-visible', searchQuery.length > 0);
        renderPoskoList();
        renderWilayahList();
      });
      if (clearEl) {
        clearEl.addEventListener('click', function () {
          searchQuery = '';
          if (searchPosko) searchPosko.value = '';
          if (searchWilayah) searchWilayah.value = '';
          if (clearPosko) clearPosko.classList.remove('is-visible');
          if (clearWilayah) clearWilayah.classList.remove('is-visible');
          renderPoskoList();
          renderWilayahList();
        });
      }
    }

    bindSearch(searchPosko, clearPosko);
    bindSearch(searchWilayah, clearWilayah);

    var sortSelect = document.getElementById('sort-wilayah');
    if (sortSelect) {
      sortSelect.addEventListener('change', function () {
        activeSortMode = sortSelect.value;
        renderWilayahList();
      });
    }

    if (resetBtn) {
      resetBtn.addEventListener('click', function () {
        if (typeof map !== 'undefined') map.closePopup();
        stopTimelinePlayback();
        timelineIndex = -1;
        activeDayNightFilter = 'all';
        document.querySelectorAll('[data-daynight]').forEach(function (b) {
          b.classList.toggle('is-active', b.getAttribute('data-daynight') === 'all');
        });
        applyHotspotFilters();
        hideDetailCard();
        fitNorthSumatraBounds(true);
      });
    }

    document.addEventListener('click', function (e) {
      var btn = e.target.closest('[data-fly-posko]');
      if (!btn) return;
      var key = btn.getAttribute('data-fly-posko');
      for (var i = 0; i < poskoItems.length; i++) {
        if (poskoItems[i].key === key) {
          selectPoskoItem(poskoItems[i], true);
          break;
        }
      }
    });

    if (window.innerWidth <= 768) {
      document.body.classList.add('dock-collapsed');
    }
    syncToggleLabel();
  }

  function setupMapEnhancements() {
    if (typeof map === 'undefined') return;

    L.control.scale({
      position: 'bottomleft',
      imperial: false,
      maxWidth: 140
    }).addTo(map);

    var coordEl = document.getElementById('coord-readout');
    if (coordEl) {
      map.on('mousemove', function (e) {
        coordEl.textContent = e.latlng.lat.toFixed(4) + ', ' + e.latlng.lng.toFixed(4);
      });
    }

    map.on('click', function (e) {
      if (e && e.originalEvent && e.originalEvent._isFeatureClick) return;
      if (selectedDistrictLayer) {
        clearDistrictSelection();
        activeItemKey = null;
        renderActiveTabList();
      }
    });

    applyChoroplethOpacity(currentOpacity);
    switchBasemap(activeBasemapKey);

    if (!window.location.hash) {
      setTimeout(function () {
        fitNorthSumatraBounds(false);
      }, 60);
    }
  }

  document.addEventListener('DOMContentLoaded', function () {
    updateMetricSummary();
    collectDataRecords();
    setupThermalHeatmapCanvas();
    renderPoskoList();
    renderWilayahList();
    setupDockInteractions();
    setupCustomLayerControls();
    attachDistrictHoverEffects();
    attachPoskoHoverTooltips();
    setupTimelineDock();
    setupMapEnhancements();
  });
})();
