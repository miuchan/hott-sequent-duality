#let article(locale, meta, cjk, body) = {
  let fonts = if cjk == none { ("Libertinus Serif",) } else { ("Libertinus Serif", cjk) }
  set document(
    title: meta.title,
    keywords: ("HoTT", "sequent calculus", "GMZ", "cubical type theory"),
  )
  set page(paper: "a4", margin: (x: 25mm, top: 23mm, bottom: 22mm), numbering: "1")
  set text(font: fonts, lang: locale, size: 10.7pt)
  set par(leading: 0.65em, spacing: 0.80em, justify: true)
  set heading(numbering: "1.1", supplement: [§])
  set math.equation(numbering: "(1)", supplement: meta.equation-label)
  show heading.where(level: 1): set block(above: 1.25em, below: 0.56em)
  show heading.where(level: 2): set block(above: 0.92em, below: 0.4em)
  show bibliography: set text(size: 9.5pt)
  show bibliography: set par(leading: 0.50em, spacing: 0.42em)

  let title = meta.at("title-lines", default: (meta.title,)).map(line => [#line]).join(linebreak())
  align(center, [
    #set par(justify: false)
    #text(size: 21pt, weight: "bold")[#title]
    #v(0.65em)
    #text(size: 12pt)[#meta.subtitle]
  ])
  v(0.85em)
  block(sticky: true)[*#meta.abstract-label*]
  meta.abstract
  v(0.4em)
  body
}
