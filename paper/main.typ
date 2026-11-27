#import "shared/metadata.typ": editions
#import "shared/layout.typ": article

#let locale = sys.inputs.at("lang", default: "en")
#assert(locale in editions, message: "lang must be one of zh, en, ja, eo")
#let meta = editions.at(locale)
#let cjk = sys.inputs.at("cjk", default: meta.cjk)
#let sections = (
  "introduction",
  "simple-types",
  "dependent-calculus",
  "homotopy-localization",
  "higher-inductive-types",
  "cubical-calculus",
  "scope",
)

#article(locale, meta, cjk)[
  #for section in sections [
    #include ("editions/" + locale + "/" + section + ".typ")
  ]
  #block(breakable: false, width: 100%)[
    #bibliography("references.bib", title: meta.bibliography-label, style: "ieee")
  ]
]
