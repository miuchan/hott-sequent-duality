#import "layout.typ": article

#let locale = sys.inputs.at("lang", default: "en")
#assert(locale in ("zh", "en", "ja", "eo"), message: "lang must be one of zh, en, ja, eo")
#let edition = "editions/" + locale + "/"
#import (edition + "front-matter.typ"): front-matter

#let sections = (
  "introduction",
  "simple-types",
  "dependent-calculus",
  "homotopy-localization",
  "higher-inductive-types",
  "cubical-calculus",
  "cubical-reduction",
  "scope",
)

#article(locale, front-matter)[
  #for section in sections [
    #include (edition + section + ".typ")
  ]
  #bibliography("references.bib", title: front-matter.bibliography-label, style: "ieee")
]
