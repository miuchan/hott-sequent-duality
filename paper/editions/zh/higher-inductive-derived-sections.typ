#import "../../math/notation.typ": Idmap, Map

== 立方胞腔代数的导出截面 <hit-cubical-derived-sections>

令 $cal(A)_B$ 为固定良型立方胞腔签名的严格代数范畴，代数带有选定的复合。允许 @hit-dependent-sort-systems 的依赖排序系统。令 $cal(P)_B$ 为各排序上 $B$ 上方立方预层范畴的积，$U:cal(A)_B arrow cal(P)_B$ 取各排序的全载体。对 $cal(P)_B$ 取由 $B$ 上方逐分量立方同伦生成的同余，令 $V_B$ 为在商范畴中成为同构的映射。逆等式可由有限同伦折线给出，因此这个定义也适用于全预层上没有 $B$ 上方所选复合的依赖排序。置 $W_B=U^(-1)(V_B)$。

按 @homotopy-localization 的方法，分别沿 $W_B$ 和 $V_B$ 局部化代数范畴与载体范畴。在较大的元理论宇宙中考虑这些范畴。载体函子 $U$ 诱导局部化之间的函子。$W_B$ 恰为代数局部化中等价的原像。局部化首先反演 $W_B$ 中的每个箭头。同时，代数范畴到普通载体商范畴的函子经由代数局部化。因此任何在局部化中成为等价的原箭头依定义都属于 $W_B$。

*定理。* 严格初始代数 $H_B$ 的像在 $cal(A)_B[W_B^(-1)]$ 中初始。展示代数 $p:E arrow H_B$ 的导出代数截面空间可缩。@hit-presheaf-initiality 或 @hit-dependent-sort-systems 的严格截面给出该空间一点，施行载体函子并在广义输入处求值即为该输入处显式切的像。对严格比较属于 $W$ 的相容参数改变，导出截面比较是等价，并与连续改变的复合相容。

*证明。* 在普通代数范畴中，唯一的 $H_B arrow A$ 组成从常值 $H_B$ 到恒等函子的自然变换，其在 $H_B$ 的分量为恒等。该自然变换下降到局部化。把它视作从 $cal(A)_B times [1]$ 到局部化的函子，它在两个端点都将 $W_B$ 送到等价。对 $[1]$ 上的函子范畴应用局部化的泛性质，即得到从 $cal(A)_B[W_B^(-1)] times [1]$ 出发的函子，因为函子范畴中的等价可在两个端点检测。对局部化的任意对象，自然性把从 $H_B$ 出发的映射空间收缩到该变换的相应分量，因为 $H_B$ 处的分量是恒等。因此 $H_B$ 初始。@mazel-gee

用上划线表示局部化中的像。$p:E arrow H_B$ 的截面空间是下列映射在 $Idmap_(overline(H_B))$ 处的同伦纤维：
$
  Map(overline(H_B),overline(E)) arrow^(overline(p) compose -) Map(overline(H_B),overline(H_B)).
$
两端都因初始性而可缩。严格截面 $s$ 通过 $p s=Idmap_(H_B)$ 给出一点。在排序 $j$ 上的广义输入 $u:X arrow U_j H_B$ 处，施行该排序的局部化载体函子，再预复合 $overline(u)$。结果落在载体映射空间之间的箭头 $Map(overline(X),overline(U_j E)) arrow Map(overline(X),overline(U_j H_B))$ 在 $overline(u)$ 处的同伦纤维中。它将 $s$ 送到 $U_j(s)u$ 及原有的交换三角，正是在截面替换下求值的头。对依赖排序，前面的截面分量按 @hit-dependent-sort-systems 给出展示指标。所编译的切具有选定代表的严格计算等式，并由此给出导出空间中的像。

设 $v:B' arrow B$ 有指定的良型重索引。拉回保持基底上方的区间同伦，因此保持 $V_B$ 及 $W_B$。令 $c_v:H_(B') arrow v^*H_B$ 为初始性给出的严格比较。对 $p:E arrow H_B$，取从 $Map(overline(H_(B')),overline(v^*E))$ 到 $Map(overline(H_(B')),overline(v^*H_B))$ 的复合映射在 $overline(c_v)$ 处的同伦纤维。重索引后预复合 $c_v$ 把原导出截面空间送入该纤维，而纤维由 $H_(B')$ 的初始性可缩。在严格层面，$v^*(s)c_v$ 是 $c_v$ 的提升。拉回的泛性质把它识别为 $c_v^*v^*(p)$ 的唯一严格截面。这个拉回有由限制得到的展示复合，以及成对字段所诱导的代数运算。

若 $c_v$ 属于 $W_(B')$，沿其像预复合在两个映射空间上都给出等价，将 $overline(v^*H_B)$ 的恒等处的纤维与 $overline(c_v)$ 处的纤维识别。由此得到重索引到拉回载体的等价。相继重索引的比较在迭代拉回的标准识别下按初始性复合。将这些恒等式局部化，得到与复合相容的导出截面比较及其选定的严格点。具体而言，@hit-terminal-lift-profile 和 @hit-tower-lift-profile 的假设覆盖具有相应良型提升的签名和依赖排序系统。$square$

本定理在严格立方代数范畴的局部化中比较编译后的切及导出截面空间。@hit-infinity-models 的同伦相容代数范畴使用自身的签名解释。
