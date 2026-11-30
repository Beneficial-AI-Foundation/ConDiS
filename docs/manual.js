// Keep the mathematical statement visible while its checked Lean excerpts can be expanded.
document.addEventListener("DOMContentLoaded", () => {
  for (const title of document.querySelectorAll(".atom-title[data-for]")) {
    const atom = title.nextElementSibling;
    if (!atom?.matches(".bp_wrapper")) continue;
    const heading = atom.querySelector(".bp_heading_title_row_statement");
    if (heading) {
      title.id = title.dataset.for;
      heading.append(" ", title);
    }
  }

  for (const code of document.querySelectorAll("code.hl.lean.block")) {
    if (code.closest("details") || code.classList.contains("bp_external_decl_signature")) continue;
    const declaration = code.textContent.match(/(?:^|\n)(?:(?:noncomputable|private|partial) )*(?:def|theorem|inductive|structure|abbrev|lemma)\s+([^\s({:]+)/u);
    const details = document.createElement("details");
    const summary = document.createElement("summary");
    details.className = "lean-source";
    summary.textContent = declaration ? "Lean · " + declaration[1] : "Lean source";
    code.before(details);
    details.append(summary, code);
  }

  function revealSource() {
    const target = document.getElementById(decodeURIComponent(location.hash.slice(1)));
    const details = target?.closest("details.lean-source");
    if (details) {
      details.open = true;
      target.scrollIntoView();
    }
  }
  window.addEventListener("hashchange", revealSource);
  revealSource();
});
