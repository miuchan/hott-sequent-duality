#let title = "同伦类型论与依赖相继式演算"
#let cjk = sys.inputs.at("cjk", default: "Songti SC")

#set document(
  title: title + " 技术补编",
  keywords: ("HoTT", "sequent calculus", "CwF", "relative localization", "cubical type theory"),
)
#set page(
  paper: "a4",
  margin: (x: 26mm, top: 24mm, bottom: 23mm),
  numbering: "1",
  number-align: center,
)
#set text(font: ("Libertinus Serif", cjk), lang: "zh", region: "CN", size: 10.75pt)
#set par(justify: true, leading: 0.7em, spacing: 0.9em)
#set heading(numbering: "1.1")
#set math.equation(numbering: "(1)", supplement: [式])

#align(center)[
  #text(size: 20pt, weight: "bold")[#title]
  #v(0.55em)
  #text(size: 12pt)[技术补编]
]
#v(0.5em)
#{
  set text(size: 10pt)
  set par(leading: 0.5em, spacing: 0.55em)
  outline(title: [目录], depth: 2)
}
#pagebreak(weak: true)

#include "foundations/simple-types.typ"
#include "foundations/dependent-syntax.typ"
#include "homotopy/context-paths.typ"
#include "homotopy/rezk-localization.typ"
#include "homotopy/mapping-spaces.typ"
#include "higher-inductive/signatures.typ"
#include "cubical/calculus.typ"
#include "cubical/computation.typ"

#pagebreak(weak: true)
#show bibliography: set text(size: 9.5pt)
#show bibliography: set par(leading: 0.55em, spacing: 0.7em)
#bibliography("../references.bib", title: [参考文献], style: "ieee")
