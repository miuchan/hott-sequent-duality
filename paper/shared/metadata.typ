// Locale-specific front matter. The proof text is in editions/.
#let editions = (
  zh: (
    title: "HoTT 与依赖相继式演算",
    subtitle: "语法同构、无穷局部化与立方计算",
    abstract-label: [摘要],
    bibliography-label: [参考文献],
    equation-label: [式],
    cjk: "Songti SC",
    abstract: [
      我们从简单类型的 Gentzen–Mints–Zucker 比较出发，构造公理式 HoTT 与依赖相继式演算之间的严格语法同构。显式单变量切刻画同时替换，左规则的局部转换刻画判断等式。两侧的无穷局部化等价，固定边界的各阶路径空间由内部迭代等同性的派生截面空间计算。圆周、图、推出和有限正维球面保留同一构造。指定的立方语法还给出局部计算模拟及单价运输的显式公式。
    ],
  ),
  en: (
    title: "Homotopy Type Theory and Dependent Sequent Calculus",
    title-lines: ("Homotopy Type Theory", "and Dependent Sequent Calculus"),
    subtitle: "Syntactic isomorphism, ∞-localization, and cubical computation",
    abstract-label: [Abstract],
    bibliography-label: [References],
    equation-label: [Equation],
    cjk: none,
    abstract: [
      Starting from the simply typed Gentzen–Mints–Zucker comparison, we construct a strict syntactic isomorphism between axiomatic homotopy type theory and a dependent sequent calculus. Explicit single-variable cuts account for simultaneous substitution, and local conversions characterize judgmental equality. The isomorphism induces an equivalence of ∞-localizations, where derived section spaces of iterated identity types compute higher paths with fixed boundaries. The construction extends to circles, graphs, pushouts, and finite positive-dimensional spheres. A specified cubical calculus also admits local computation simulation and an explicit formula for transport along the univalence path.
    ],
  ),
  ja: (
    title: "ホモトピー型理論と依存シーケント計算",
    subtitle: "構文同型・∞局所化・立方計算",
    abstract-label: [概要],
    bibliography-label: [参考文献],
    equation-label: [式],
    cjk: "Hiragino Mincho ProN",
    abstract: [
      単純型の Gentzen–Mints–Zucker 対応を出発点とし、公理的ホモトピー型理論と依存シーケント計算の厳密な構文同型を構成する。明示的な一変数カットが同時代入を表し、局所変換が判断的等しさを特徴づける。同型は ∞局所化の同値を誘導し、境界を固定した高次の道の空間は反復同一視型の導来切断空間で計算される。この構成を円周、グラフ、ホモトピー押し出し、有限正次元の球面に拡張する。指定した立方計算については局所計算の模倣と単価性の道に沿う移送の明示式も得る。
    ],
  ),
  eo: (
    title: "Homotopia tipteorio kaj dependa sekventkalkulo",
    title-lines: ("Homotopia tipteorio", "kaj dependa sekventkalkulo"),
    subtitle: "Sintaksa izomorfio, ∞-lokalizo kaj kuba komputado",
    abstract-label: [Resumo],
    bibliography-label: [Referencoj],
    equation-label: [Formulo],
    cjk: none,
    abstract: [
      Ekirante de la simplatipa komparo de Gentzen–Mints–Zucker, ni konstruas striktan sintaksan izomorfion inter aksioma homotopia tipteorio kaj dependa sekventkalkulo. Eksplicita unuvariabla tranĉo prezentas samtempan substituon, kaj lokaj konvertoj karakterizas juĝan egalecon. La izomorfio induktas ekvivalenton de ∞-lokalizoj, en kiuj derivitaj sekcispacoj de iteraciaj identectipoj kalkulas pliordajn vojojn kun fiksita rando. La konstruo etendiĝas al cirkloj, grafeoj, homotopiaj elpuŝoj kaj sferoj de finia pozitiva dimensio. Por difinita kuba kalkulo ni ankaŭ pruvas simuladon de lokaj komputoj kaj eksplicitan formulon por transporto laŭ la unuvalenteca vojo.
    ],
  ),
)
