#import "@preview/clean-math-paper:0.2.8": template, page-args, text-args-title, text-args-authors

#let author = (name: "Amamiya Miu", email: "k737566@gmail.com")
#let manuscript-date = datetime(year: 2026, month: 12, day: 21)
#let heading-color = rgb("#374CA9")
#let link-color = rgb("#008002")

#let article(locale, front-matter, body) = {
  let cjk = sys.inputs.at("cjk", default: front-matter.at("cjk", default: none))
  let fonts = if cjk == none { ("New Computer Modern",) } else { ("New Computer Modern", cjk) }
  let title = front-matter.at("title-lines", default: (front-matter.title,)).map(line => [#line]).join(linebreak())
  let abstract = front-matter.at("abstract", default: none)

  set page(..page-args, paper: "a4")
  set text(font: fonts, lang: locale, size: 10.7pt)
  set par(leading: 0.65em, spacing: 0.8em, justify: true)

  set heading(numbering: "1.1", supplement: [§])
  show heading.where(level: 1): set text(size: 14pt, fill: heading-color)
  show heading.where(level: 2): set text(size: 12pt, fill: heading-color)
  show heading.where(level: 1): set block(above: 1.25em, below: 0.56em)
  show heading.where(level: 2): set block(above: 0.92em, below: 0.4em)

  set math.equation(numbering: "(1)", supplement: front-matter.equation-label)
  show bibliography: set text(size: 9.5pt)
  show bibliography: set par(leading: 0.5em, spacing: 0.42em)

  // Scope the template to the front matter to retain the manuscript's
  // continuous equation numbering and references. The empty page options
  // let the body continue on the same page.
  template(
    title: [
      #set par(justify: false)
      #title
      #linebreak()
      #text(size: 12pt)[#front-matter.subtitle]
    ],
    authors: (author,),
    authors-style: "per-author",
    date: manuscript-date.display("[year]-[month]-[day]"),
    abstract: if abstract == none { none } else { text(font: fonts, abstract) },
    lang: locale,
    translations: (abstract: text(font: fonts, front-matter.at("abstract-label", default: [Abstract]))),
    heading-color: heading-color,
    link-color: link-color,
    page-args: (:),
    text-args-title: text-args-title + (font: fonts, fill: black),
    text-args-authors: text-args-authors + (font: fonts,),
    equation-box-inline: false,
  )[]

  set document(
    title: front-matter.at("document-title", default: front-matter.title),
    date: manuscript-date,
    description: [The original manuscript is dedicated under CC0 1.0 Universal (https://creativecommons.org/publicdomain/zero/1.0/).],
    keywords: front-matter.at("keywords", default: ("HoTT", "sequent calculus", "GMZ", "cubical type theory")),
  )
  show link: set text(fill: link-color)
  show ref: set text(fill: link-color)
  body
}
