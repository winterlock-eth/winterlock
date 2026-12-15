// The Wallet page's install button: one, for the visitor's browser. A plain script, no modules,
// loaded right after the buttons so it changes them before the page is drawn. It reads the browser
// from navigator only; nothing is sent or stored. Without it the page shows the Chrome button and,
// under "Other browsers", open, the Firefox one.
(function () {
  "use strict";

  // The install the page leads with: "chrome" for a Chromium browser (Chrome, Brave, Edge, Arc,
  // Opera), "firefox", "mobile" for a phone or a tablet, "other" for the rest (Safari, unknown).
  // brands and mobile are navigator.userAgentData's where the browser has it; touchPoints is
  // navigator.maxTouchPoints, because an iPad asking for the desktop site says it is a Mac.
  // An Android tablet's Chrome reports mobile as false, so the user agent is read for phones too.
  function browserFor({ userAgent = "", brands = [], mobile = false, touchPoints = 0 } = {}) {
    if (mobile === true || /Android|iPhone|iPad|iPod|Mobi/.test(userAgent) ||
        (/Macintosh/.test(userAgent) && touchPoints > 1)) return "mobile";
    if (/Firefox\//.test(userAgent)) return "firefox";
    if (brands.some((b) => b && b.brand === "Chromium") || /Chrome\/|Chromium\//.test(userAgent)) return "chrome";
    return "other";
  }

  // Whether the browser offers its share sheet for data: navigator.share, and canShare's yes where
  // the browser has canShare.
  function canShare(nav, data) {
    if (!nav || typeof nav.share !== "function") return false;
    return typeof nav.canShare !== "function" || nav.canShare(data) === true;
  }

  if (typeof module === "object" && module.exports) module.exports = { browserFor, canShare };
  if (typeof document === "undefined") return;

  const install = document.querySelectorAll("[data-cta-install]");
  const phone = document.querySelector("[data-cta-mobile]");
  if (!install.length || !phone) return;
  const ua = navigator.userAgentData;
  const kind = browserFor({
    userAgent: navigator.userAgent,
    brands: (ua && ua.brands) || [],
    mobile: !!(ua && ua.mobile),
    touchPoints: navigator.maxTouchPoints || 0,
  });

  if (kind === "mobile") {
    // No install button on a phone or a tablet: Share, where the browser has a share sheet, and a
    // button that copies the page's link. Copy shows the button's done state (B-1) for 1.6 s; the
    // live region says what happened. The link to the Security page stays.
    install.forEach((el) => el.remove());
    phone.hidden = false;
    const share = phone.querySelector("[data-cta-share]");
    const copy = phone.querySelector("[data-cta-copy]");
    const said = phone.querySelector("[aria-live]");
    const page = { title: document.title, url: location.href };
    if (canShare(navigator, page)) {
      share.addEventListener("click", async () => {
        said.textContent = "";
        try {
          await navigator.share(page);
        } catch (e) {
          if (!e || e.name !== "AbortError") said.textContent = "Share did not work here; copy the link instead";
        }
      });
    } else {
      share.remove();
    }
    let done = 0;
    copy.addEventListener("click", async () => {
      clearTimeout(done);
      try {
        await navigator.clipboard.writeText(location.href);
        copy.classList.add("is-done");
        said.textContent = "Copied";
        done = setTimeout(() => { copy.classList.remove("is-done"); said.textContent = ""; }, 1600);
      } catch (e) {
        copy.classList.remove("is-done");
        said.textContent = "Copy did not work here; copy the address bar instead";
      }
    });
    return;
  }

  // "Other browsers" shares its line with the link to the Security page; its choices open under
  // that line, so neither moves. Written open for a page without JavaScript; closed here.
  const toggle = document.querySelector('[aria-controls="cta-other"]');
  const other = document.getElementById("cta-other");
  const show = (open) => {
    toggle.setAttribute("aria-expanded", String(open));
    other.hidden = !open;
  };
  show(false);
  toggle.addEventListener("click", () => show(toggle.getAttribute("aria-expanded") !== "true"));

  if (kind === "other") document.querySelector("[data-cta-runs]").hidden = false;
  if (kind === "firefox") {
    // Firefox's button leads and Chrome's goes under "Other browsers", each keeping its link.
    const chrome = document.querySelector('[data-browser="chrome"]');
    const firefox = document.querySelector('[data-browser="firefox"]');
    const under = firefox.parentElement;
    chrome.replaceWith(firefox);
    under.prepend(chrome);
    firefox.classList.replace("btn--secondary", "btn--primary");
    chrome.classList.replace("btn--primary", "btn--secondary");
  }
})();
