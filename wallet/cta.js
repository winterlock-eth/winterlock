// The Wallet page's install button: one, for the visitor's browser. A plain script, no modules,
// loaded right after the buttons so it changes them before the page is drawn. It reads the browser
// from navigator only; nothing is sent or stored. Without it the page shows the Chrome button and,
// under "Other browsers", the Firefox one.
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

  if (typeof module === "object" && module.exports) module.exports = { browserFor };
  if (typeof document === "undefined") return;

  const install = document.querySelector("[data-cta-install]");
  const phone = document.querySelector("[data-cta-mobile]");
  if (!install || !phone) return;
  const ua = navigator.userAgentData;
  const kind = browserFor({
    userAgent: navigator.userAgent,
    brands: (ua && ua.brands) || [],
    mobile: !!(ua && ua.mobile),
    touchPoints: navigator.maxTouchPoints || 0,
  });

  if (kind === "mobile") {
    // No install button on a phone or a tablet: a button that copies the page's link instead. It
    // shows the button's done state (B-1) for 1.6 s; the live region says what happened.
    install.remove();
    phone.hidden = false;
    const button = phone.querySelector("button");
    const said = phone.querySelector("[aria-live]");
    let done = 0;
    button.addEventListener("click", async () => {
      clearTimeout(done);
      try {
        await navigator.clipboard.writeText(location.href);
        button.classList.add("is-done");
        said.textContent = "Copied";
        done = setTimeout(() => { button.classList.remove("is-done"); said.textContent = ""; }, 1600);
      } catch (e) {
        button.classList.remove("is-done");
        said.textContent = "Copy did not work here; copy the address bar instead";
      }
    });
    return;
  }

  if (kind === "other") install.querySelector("[data-cta-runs]").hidden = false;
  if (kind === "firefox") {
    // Firefox's button leads and Chrome's goes under "Other browsers", each keeping its link.
    const chrome = install.querySelector('[data-store="chrome"]');
    const firefox = install.querySelector('[data-store="firefox"]');
    const other = firefox.parentElement;
    chrome.replaceWith(firefox);
    other.prepend(chrome);
    firefox.classList.replace("btn--secondary", "btn--primary");
    chrome.classList.replace("btn--primary", "btn--secondary");
  }
})();
