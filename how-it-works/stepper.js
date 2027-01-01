/* Interactive "Who signs what" walkthrough on /how-it-works/. Its four steps are tabs
   (design/visuals/tabs.js shows them); this script keeps the diagram, the counter, Previous and
   Next in step with the shown tab, and says what changed.
   Plain JS, no libraries, no network calls, no animation loops. */
(function () {
  'use strict';

  var root = document.getElementById('signer-flow');
  if (!root) return;

  var tabs = Array.prototype.slice.call(root.querySelectorAll('[role="tab"]'));
  if (!tabs.length) return;

  var prevBtn = root.querySelector('[data-step-prev]');
  var nextBtn = root.querySelector('[data-step-next]');
  var counter = root.querySelector('[data-step-counter]');
  var liveRegion = document.getElementById('signer-flow-status');

  var actors = {
    manager: root.querySelector('[data-actor="manager"]'),
    records: root.querySelector('[data-actor="records"]'),
    browser: root.querySelector('[data-actor="browser"]')
  };

  var actorStatuses = {
    manager: root.querySelector('[data-actor-status="manager"]'),
    records: root.querySelector('[data-actor-status="records"]'),
    browser: root.querySelector('[data-actor-status="browser"]')
  };

  var links = {
    managerRecords: root.querySelector('[data-link="manager-records"]'),
    recordsBrowser: root.querySelector('[data-link="records-browser"]')
  };

  var recordEls = {
    1: root.querySelector('[data-record="1"]'),
    2: root.querySelector('[data-record="2"]'),
    3: root.querySelector('[data-record="3"]')
  };

  // A record's state is a state mark: its glyph from icons.svg and its word. Active is
  // yes, cleared is no (danger); an empty record shows its word alone, muted.
  var SPRITE = '../design/icons.svg';
  var RECORD_MARKS = {
    active: ['state-mark--protected', 'state-yes'],
    cleared: ['state-mark--danger', 'state-no']
  };

  function icon(className, name) {
    var svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
    var use = document.createElementNS('http://www.w3.org/2000/svg', 'use');
    svg.setAttribute('class', className);
    svg.setAttribute('focusable', 'false');
    use.setAttribute('href', SPRITE + '#' + name);
    svg.appendChild(use);
    return svg;
  }

  function showRecordState(el, state, text) {
    var mark = RECORD_MARKS[state];
    el.className = 'flow-record__state state-mark ' + (mark ? mark[0] : 't-muted');
    el.textContent = '';
    if (mark) {
      var svg = icon('state-mark__glyph', mark[1]);
      svg.setAttribute('aria-hidden', 'true');
      el.appendChild(svg);
    }
    el.appendChild(document.createTextNode(text));
  }

  // A link between two actors: an arrow from icons.svg, as none of the faces has one, or a sign.
  function showLink(el, link) {
    el.setAttribute('data-state', link.state);
    el.textContent = link.glyph || '';
    if (link.arrow) el.appendChild(icon('flow-link__arrow' + (link.arrow === 'back' ? ' flow-link__arrow--back' : ''), 'nav-arrow'));
  }

  var active = { state: 'active', text: 'Active' };
  var retired = { state: 'cleared', text: 'Retired' };
  var STEPS = {
    1: {
      actors: {
        manager: { active: true, tone: 'active', status: 'Authorizes the device' },
        records: { active: true, tone: 'active', status: 'Device active for this Safe' },
        browser: { active: false, tone: 'idle', status: 'Provides device key' }
      },
      links: {
        managerRecords: { state: 'active', arrow: 'to' },
        recordsBrowser: { state: 'muted', arrow: 'back' }
      },
      records: { 1: active, 2: active, 3: { state: 'empty', text: 'Empty' } },
      announce: 'Step 1 of 4. The manager grants the device access to this Safe.'
    },
    2: {
      actors: {
        manager: { active: true, tone: 'active', status: 'Authorizes the tree' },
        records: { active: true, tone: 'active', status: 'D6 tree active for two nonces' },
        browser: { active: true, tone: 'active', status: 'Creates four one-time keys' }
      },
      links: {
        managerRecords: { state: 'active', arrow: 'to' },
        recordsBrowser: { state: 'active', arrow: 'back' }
      },
      records: { 1: active, 2: active, 3: active },
      announce: 'Step 2 of 4. The manager enrolls a tree for two Safe nonces.'
    },
    3: {
      actors: {
        manager: { active: false, tone: 'idle', status: 'Idle' },
        records: { active: true, tone: 'active', status: 'Checks the D6 approval' },
        browser: { active: true, tone: 'active', status: 'Reserves a leaf and signs' }
      },
      links: {
        managerRecords: { state: 'idle', glyph: '—' },
        recordsBrowser: { state: 'active', arrow: 'back' }
      },
      records: { 1: active, 2: active, 3: { state: 'active', text: 'Verifies' } },
      announce: 'Step 3 of 4. The browser signs with a one-time key and the contract checks the approval.'
    },
    4: {
      actors: {
        manager: { active: true, tone: 'active', status: 'Retires the group' },
        records: { active: true, tone: 'danger', status: 'Device and tree retired' },
        browser: { active: false, tone: 'danger', status: 'Needs fresh credentials' }
      },
      links: {
        managerRecords: { state: 'active', arrow: 'to' },
        recordsBrowser: { state: 'revoked', glyph: '×' }
      },
      records: { 1: active, 2: retired, 3: retired },
      announce: 'Step 4 of 4. The manager retires the device and tree on this chain.'
    }
  };

  var currentStep = 1;

  function setStep(stepNum, options) {
    var opts = options || {};
    var n = Math.max(1, Math.min(tabs.length, stepNum));
    var state = STEPS[n];
    if (!state) return;

    currentStep = n;
    root.setAttribute('data-step', String(n));

    var actorKeys = ['manager', 'records', 'browser'];
    for (var a = 0; a < actorKeys.length; a++) {
      var key = actorKeys[a];
      var card = actors[key];
      var statusEl = actorStatuses[key];
      var actorState = state.actors[key];
      if (card && actorState) {
        card.setAttribute('data-active', actorState.active ? 'true' : 'false');
        card.setAttribute('data-tone', actorState.tone);
      }
      if (statusEl && actorState) {
        statusEl.textContent = actorState.status;
      }
    }

    if (links.managerRecords) {
      showLink(links.managerRecords, state.links.managerRecords);
    }
    if (links.recordsBrowser) {
      showLink(links.recordsBrowser, state.links.recordsBrowser);
    }

    for (var s = 1; s <= 3; s++) {
      var recordEl = recordEls[s];
      var recordInfo = state.records[s];
      if (!recordEl || !recordInfo) continue;
      recordEl.setAttribute('data-record-state', recordInfo.state);
      var stateText = recordEl.querySelector('.flow-record__state');
      if (stateText) {
        showRecordState(stateText, recordInfo.state, recordInfo.text);
      }
    }

    if (counter) {
      counter.textContent = 'Step ' + n + ' of ' + tabs.length;
    }

    // A button that turns disabled under focus hands focus to the other one.
    var focusedBefore = document.activeElement;
    if (prevBtn) {
      prevBtn.disabled = n === 1;
    }
    if (nextBtn) {
      nextBtn.disabled = n === tabs.length;
    }
    if (focusedBefore === prevBtn && prevBtn.disabled && nextBtn) {
      nextBtn.focus();
    } else if (focusedBefore === nextBtn && nextBtn.disabled && prevBtn) {
      prevBtn.focus();
    }

    if (opts.announce && liveRegion) {
      liveRegion.textContent = state.announce;
    }
  }

  root.addEventListener('tabs:change', function (event) {
    var index = tabs.indexOf(event.detail);
    if (index === -1) return;
    setStep(index + 1, { announce: true });
  });

  if (prevBtn) {
    prevBtn.addEventListener('click', function () {
      if (currentStep > 1) {
        tabs[currentStep - 2].click();
      }
    });
  }

  if (nextBtn) {
    nextBtn.addEventListener('click', function () {
      if (currentStep < tabs.length) {
        tabs[currentStep].click();
      }
    });
  }

  var shown = 0;
  for (var t = 0; t < tabs.length; t++) {
    if (tabs[t].getAttribute('aria-selected') === 'true') shown = t;
  }
  setStep(shown + 1, { announce: false });
})();
