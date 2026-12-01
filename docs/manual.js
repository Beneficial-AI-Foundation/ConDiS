// Blueprint generates the statement's heading and stable id. Put the author's title there.
document.addEventListener("DOMContentLoaded", () => {
  for (const title of document.querySelectorAll(".atom-title[data-for]")) {
    const atom = title.nextElementSibling;
    if (!atom?.matches(".bp_wrapper")) continue;
    const heading = atom.querySelector(".bp_heading_title_row_statement");
    if (!heading) continue;
    const permalink = new URL(location.href);
    permalink.hash = atom.id;
    const link = document.createElement("a");
    link.href = permalink.href;
    link.textContent = title.textContent;
    title.replaceChildren(link);
    title.id = title.dataset.for;
    heading.append(title);
  }

  // The same "Work in progress" capsule as on the app's page, beside the title of every page.
  const titleBox = document.querySelector("header .header-title-wrapper");
  if (titleBox && !titleBox.querySelector(".wip-mark")) {
    const mark = document.createElement("span");
    mark.className = "wip-mark";
    mark.textContent = "Work in progress";
    titleBox.append(mark);

    // The search box lies over the right end of the header. Where it would cover the capsule,
    // a second capsule shows at the top of the page's text instead (`wip-below`, manual.css).
    const page = document.querySelector("main .content-wrapper");
    if (page) {
      const below = mark.cloneNode(true);
      below.classList.add("wip-mark-below");
      page.prepend(below);
      let watched = null;
      const sizes = new ResizeObserver(() => place());
      function place() {
        const search = document.getElementById("search-wrapper");
        if (!search) return;
        if (search !== watched) {
          watched = search;
          sizes.observe(search);
        }
        const covered =
          mark.getBoundingClientRect().right + 8 > search.getBoundingClientRect().left;
        document.body.classList.toggle("wip-below", covered);
      }
      sizes.observe(titleBox);
      const title = titleBox.querySelector(".header-title");
      if (title) sizes.observe(title);
      // A script adds the search box to the header after the page has loaded.
      new MutationObserver(place).observe(titleBox.parentElement, { childList: true });
      place();
    }
  }

  // A link back to the app, on every page. The app serves the manual one folder below itself
  // ("docs/"), and every page of the manual has a <base> at the manual's root, so "../" is the
  // app wherever the two are published. When the reader came straight from the app, the link
  // goes back in history instead, and the app's page returns as it was left.
  function appLink(place) {
    const link = document.createElement("a");
    link.className = "app-link app-link-" + place;
    link.href = "../";
    link.textContent = "\u2190 App";
    link.dataset.tip = "Back to the app";
    link.addEventListener("click", event => {
      const from = document.referrer.split(/[?#]/)[0];
      if (from && from === link.href && history.length > 1) {
        event.preventDefault();
        history.back();
      }
    });
    return link;
  }
  // Wide pages show it in the corner above the table of contents. Narrow pages have no such
  // corner, so they show a second copy before the title.
  const corner = document.querySelector("header .header-logo-wrapper");
  if (corner && !corner.querySelector(".app-link")) corner.append(appLink("wide"));
  if (titleBox && !titleBox.querySelector(".app-link")) titleBox.prepend(appLink("narrow"));

  function revealFragment() {
    const target = document.getElementById(location.hash.slice(1));
    if (!target) return;
    let panel = target.closest("details:not([open])");
    if (!panel) return;
    while (panel) {
      panel.open = true;
      panel = panel.parentElement?.closest("details:not([open])");
    }
    target.scrollIntoView();
  }
  window.addEventListener("hashchange", revealFragment);
  revealFragment();
});

// One bubble for every hover explanation, as on the app's page. An element with a data-tip
// attribute shows its text after a short pause on hover, or at once on keyboard focus. The bubble
// sits under the element, or above it when there is no room, and never takes the pointer.
(function () {
  let bubble = null;
  let shownFor = null;
  let timer = 0;
  function hideTip() {
    clearTimeout(timer);
    shownFor = null;
    if (bubble) bubble.classList.remove("on");
  }
  function showTip(target) {
    const text = target.getAttribute("data-tip");
    if (!text || !document.contains(target)) return;
    if (!bubble) {
      bubble = document.createElement("div");
      bubble.id = "condis-tip";
      bubble.setAttribute("role", "tooltip");
      document.body.appendChild(bubble);
    }
    bubble.textContent = text;
    const box = target.getBoundingClientRect();
    const w = bubble.offsetWidth;
    const h = bubble.offsetHeight;
    const centre = box.left + box.width / 2;
    const left = Math.max(8, Math.min(centre - w / 2, window.innerWidth - w - 8));
    const below = box.bottom + 9 + h <= window.innerHeight - 8;
    bubble.style.left = Math.round(left) + "px";
    bubble.style.top = Math.round(below ? box.bottom + 9 : box.top - h - 9) + "px";
    bubble.classList.add("on");
    shownFor = target;
  }
  function tipTarget(node) {
    return node && node.closest ? node.closest("[data-tip]") : null;
  }
  document.addEventListener("mouseover", e => {
    const target = tipTarget(e.target);
    if (target === shownFor) return;
    hideTip();
    if (target) timer = setTimeout(() => showTip(target), 220);
  });
  document.addEventListener("focusin", e => {
    const target = tipTarget(e.target);
    if (target && target.matches(":focus-visible")) { hideTip(); showTip(target); }
  });
  document.addEventListener("focusout", hideTip);
  document.addEventListener("mousedown", hideTip);
  document.addEventListener("keydown", e => { if (e.key === "Escape") hideTip(); });
  document.documentElement.addEventListener("mouseleave", hideTip);
  window.addEventListener("scroll", hideTip, true);
})();
