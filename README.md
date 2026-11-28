# Homotopy Type Theory and Dependent Sequent Calculus

The paper proves a strict isomorphism between the syntactic categories with families of a dependent sequent calculus and a specified axiomatic HoTT. Local proof transformations characterize judgmental equality. The comparison extends to higher localizations, general higher inductive-inductive signatures in a specified language, and a CCHM-style cubical calculus.

本文证明依赖相继式演算与指定 HoTT 之间的严格语法同构，并研究局部化后的映射空间、高阶归纳类型和立方演算中的单价运输。

## Read the paper

The four editions share the topic order, core formulas, and bibliography. Download the PDFs from the [latest GitHub Release](https://github.com/miuchan/hott-sequent-duality/releases/latest).

| Edition | PDF download | Typst source |
| --- | --- | --- |
| English (main edition) | [Read](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent.pdf) | [en/](paper/editions/en/) |
| 简体中文 | [阅读](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent-zh.pdf) | [zh/](paper/editions/zh/) |
| 日本語 | [読む](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent-ja.pdf) | [ja/](paper/editions/ja/) |
| Esperanto | [Legi](https://github.com/miuchan/hott-sequent-duality/releases/latest/download/hott-sequent-eo.pdf) | [eo/](paper/editions/eo/) |

Each edition presents the definitions, worked examples, and proof arguments in the relevant sections of the paper.

## Citation and licenses

Cite the English main edition with the tag of the release you read. The pinned citation is in [CITATION.cff](CITATION.cff).

The original manuscript text and mathematical content in the Typst sources and PDFs are dedicated under [CC0 1.0 Universal](LICENSE-CC0). The Typst implementation, Lean code, build scripts, and GitHub Actions workflow are licensed under the [MIT License](LICENSE).

## Mathematical results

- **Simple types and fixed contexts.** The implicational calculus recovers the fixed-context categories and translation in the original Gentzen–Mints–Zucker theorem.
- **Dependent types and axiomatic univalence.** Explicit cuts and dependent left rules give a strict isomorphism preserving dependent products, dependent sums, identity types with path induction, and a Tarski universe with its univalence axiom.
- **Higher localization and mapping spaces.** The Rezk model gives the localization comparison. Derived sections of identity telescopes compute iterated path spaces with fixed boundaries in the localized mapping spaces.
- **Higher inductive types.** The compiler handles all well-formed Kaposi–Kovács signatures. Their algebras satisfy coherent Čech descent in Grothendieck ∞-toposes, and their homotopy-initial algebras are stable under arbitrary parameter pullback. Cubical constructor presentations with equational input domains and conditional laws admit strict initial algebras and relative free extensions. Effective descent glues local cubical algebras and strict sections with the specified identifications. For the ordinary cubical localization, Čech completion inverts exactly the original maps that become weak equivalences on a cover, the least enlargement required for descent.
- **Cubical type theory.** The CCHM-style comparison preserves faces, Kan composition, Glue, the Russell universe, and the cubical circle. Finite readback decides typed equality and yields a strongly normalizing and confluent revised cut procedure with hereditary mixed substitution. It also gives a decision procedure for fully annotated Church judgments. The original raw directed relation has irreducible cuts, unjoinable peaks, and infinite reductions.

## Build the PDFs

The editions were verified with **Typst 0.15.1**. They use [clean-math-paper 0.2.8](https://typst.app/universe/package/clean-math-paper/). Typst needs network access to fetch the package and its dependencies on a cold cache. The editions use built-in Latin and math fonts. For Chinese and Japanese, install a Simplified Chinese serif font and a Japanese serif font. The defaults are **Songti SC** and **Hiragino Mincho ProN** on macOS.

From the repository root, build all four PDFs into `output/pdf/`.

```sh
./scripts/build-paper.sh
```

Set these variables to choose a compiler path and local fonts.

```sh
TYPST=/path/to/typst \
  FONT_ZH="Noto Serif CJK SC" \
  FONT_JA="Noto Serif CJK JP" \
  ./scripts/build-paper.sh
```

For a single edition, use `paper/main.typ`. The accepted values of `lang` are `en`, `zh`, `ja`, and `eo`. English is the default.

```sh
mkdir -p output/pdf
typst compile paper/main.typ output/pdf/hott-sequent.pdf
typst compile --input lang=zh paper/main.typ output/pdf/hott-sequent-zh.pdf
```

For a single Chinese or Japanese build, use `--input "cjk=FONT NAME"` to choose a different font. Run `typst fonts` for the installed family names.

To set the displayed paper date locally, use `PAPER_DATE=2026-11-28 ./scripts/build-paper.sh`, or pass `--input paper-date=2026-11-28` to `typst compile`. Use the `YYYY-MM-DD` format.

The [GitHub Actions workflow](.github/workflows/paper.yml) builds the four editions on pushes to `main` and to `v*` tags. It uses the checked-out revision’s committer timestamp for PDF metadata and the corresponding calendar date in `Asia/Shanghai` for the displayed date. A successful tagged build publishes all four PDFs to the GitHub Release for that tag.

## Check the Lean formalization

- [CCHMGeometry.lean](formalization/CCHMGeometry.lean) verifies the De Morgan dimension and face tests, quantification of original faces, and endpoint forcing after substitution.
- [ReadyCuts.lean](formalization/ReadyCuts.lean) verifies termination, completeness of terminal schedules, and confluence for a finite graph of total typed handlers.
- [NatComposition.lean](formalization/NatComposition.lean) verifies open natural-number normalization, conversion and hereditary substitution for one outer dimension and sides constant in the composition dimension. It connects the face tests and the compiled successor and composition operations to the scheduler.
- [NatCubical.lean](formalization/NatCubical.lean) verifies the cap-derived box fragment in arbitrary finite outer dimensions. It compares extents by face equality, decides masked conversion by charts, and proves preservation under simultaneous dimension and term substitution.
- [NatDependentSides.lean](formalization/NatDependentSides.lean) verifies typing and evaluation of boxes with one outer dimension and side lines that can vary in the composition dimension. Each line is a whole open term from the one-dimensional fragment. It checks lower-edge compatibility and verifies both selection of the true upper endpoint and the ready-cut evaluation.
- [NatCubicalSides.lean](formalization/NatCubicalSides.lean) validates lower edges and overlaps of varying side lines in arbitrary finite outer dimensions. It checks equality between cover presentations and proves agreement of direct and successive reindexing on cross-intersections.
- [NatCubicalDispatch.lean](formalization/NatCubicalDispatch.lean) verifies evaluation of boxes whose caps and open side lines are core terms. It gives the specified upper value on each active chart and proves the hereditary unit and composition laws up to the typed equations.
- [NatCubicalRecursiveCaps.lean](formalization/NatCubicalRecursiveCaps.lean) permits arbitrarily nested varying-side boxes as caps while keeping chart lines in the core. The evaluator takes typed input with lower-edge witnesses and gives judgmentally sound readback on every chart, including from the ready-cut scheduler. Its executable checker accepts cases whose recursively evaluated caps have suitable core observations at the lower edges.
- [NatCubicalRecursiveReindex.lean](formalization/NatCubicalRecursiveReindex.lean) proves that mixed substitution transports the typed equations of recursive caps to any consistent chart forcing the original one. It verifies the hereditary identity and composition laws by comparing whole side lines on overlaps.
- [NatBoundSides.lean](formalization/NatBoundSides.lean) uses bounded dimension names to allow nesting in both caps and side lines. For inputs with typing and boundary certificates it normalizes caps and whole open side lines, checks the shape of the result, and gives a source equation on every chart. It also proves that dimension renaming and endpoint substitution preserve typing and the boundary equations.
- [NatBoundSubstitution.lean](formalization/NatBoundSubstitution.lean) verifies capture-free term replacement, its interaction with dimension renaming and endpoint substitution, and their composition laws for the bounded syntax.
- [NatBoundDeMorgan.lean](formalization/NatBoundDeMorgan.lean) implements general De Morgan substitution on the bounded raw syntax. It proves that the resulting list of side charts covers exactly the substituted face and agrees with the earlier chart pullback on dimension renamings and endpoint substitutions.

```sh
proof_dir=$(mktemp -d)
lean +leanprover/lean4:v4.36.0 -o "$proof_dir/ReadyCuts.olean" formalization/ReadyCuts.lean &&
lean +leanprover/lean4:v4.36.0 -o "$proof_dir/CCHMGeometry.olean" formalization/CCHMGeometry.lean &&
LEAN_PATH="$proof_dir" lean +leanprover/lean4:v4.36.0 -o "$proof_dir/NatComposition.olean" formalization/NatComposition.lean &&
LEAN_PATH="$proof_dir" lean +leanprover/lean4:v4.36.0 -o "$proof_dir/NatCubical.olean" formalization/NatCubical.lean &&
LEAN_PATH="$proof_dir" lean +leanprover/lean4:v4.36.0 formalization/NatDependentSides.lean &&
LEAN_PATH="$proof_dir" lean +leanprover/lean4:v4.36.0 -o "$proof_dir/NatCubicalSides.olean" formalization/NatCubicalSides.lean &&
LEAN_PATH="$proof_dir" lean +leanprover/lean4:v4.36.0 -o "$proof_dir/NatCubicalDispatch.olean" formalization/NatCubicalDispatch.lean &&
LEAN_PATH="$proof_dir" lean +leanprover/lean4:v4.36.0 -o "$proof_dir/NatCubicalRecursiveCaps.olean" formalization/NatCubicalRecursiveCaps.lean &&
LEAN_PATH="$proof_dir" lean +leanprover/lean4:v4.36.0 formalization/NatCubicalRecursiveReindex.lean &&
LEAN_PATH="$proof_dir" lean +leanprover/lean4:v4.36.0 -o "$proof_dir/NatBoundSides.olean" formalization/NatBoundSides.lean &&
LEAN_PATH="$proof_dir" lean +leanprover/lean4:v4.36.0 formalization/NatBoundSubstitution.lean &&
LEAN_PATH="$proof_dir" lean +leanprover/lean4:v4.36.0 formalization/NatBoundDeMorgan.lean
```

## Source layout

- [paper/main.typ](paper/main.typ) selects the edition and is the entry point for all four PDFs.
- [paper/editions/](paper/editions/) keeps each translation's `front-matter.typ` alongside its section files. The editions follow the section order in [paper/main.typ](paper/main.typ).
- [paper/layout.typ](paper/layout.typ) defines the shared Typst template settings and typography. [paper/math/](paper/math/) contains the shared notation and displayed formulas, and [paper/references.bib](paper/references.bib) supplies the bibliography.
