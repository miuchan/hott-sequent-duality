#let csId = math.op("id")
#let csFac = math.op("fac")
#let csDNF = math.op("DNF")

== 混合上下文、面约束与显式切 <cubical-structure>

混合上下文是有限望远镜，末次扩张可以是项声明 $Gamma . A$、新维名声明 $Gamma . i$ 或面限制 $Gamma . phi$。维名和变量声明分属两个名字类，绑定处按改名识别。记 $N_(Gamma)$ 为维名集。面限制仅使用它之前的维名。下文将每一限制弱化到 $N_(Gamma)$ 后取合取，得到累计面约束 $mu_(Gamma)$。空合取为 $1_(bb(F))$，项声明与新维名声明只弱化已有约束。

=== 维与面的代数判断

在维名集 $N$ 上取自由 De Morgan 代数 $bb(I)(N)$，及由原子 $(i=0),(i=1)$ 生成的有界分配格 $bb(F)(N)$，后者加入 $(i=0) and (i=1)=0_(bb(F))$。有界格同态 $e_1:bb(I)(N) arrow bb(F)(N)$ 由 $i mapsto (i=1)$、$not i mapsto (i=0)$ 指定。记 $(r=1)=e_1(r)$、$(r=0)=e_1(not r)$。特别地，自由维代数中的 $i,not i$ 是底层分配格的两个生成元，面代数才规定两个端点原子互斥。这些代数及下述限制判断采用 CCHM §§3.1、4.1–4.2 的约定。@cchm

对支撑在 $N_(Gamma)$ 上的维表达式和面表达式，分别采用以下局部等式：
$
  r equiv_(Gamma) s : bb(I)
     &quad "当且仅当" quad
       r|_(alpha)=s|_(alpha) quad "对每个" quad alpha in csDNF(mu_(Gamma)), \
  phi equiv_(Gamma) psi : bb(F)
     &quad "当且仅当" quad mu_(Gamma) and phi=mu_(Gamma) and psi.
$ <cubical-shadow-equality>
这里 $csDNF(mu)$ 取 $mu$ 的有限析取正规形，其分量是由互不冲突的端点原子组成的合取。符号 $(-)|_(alpha)$ 表示将 $alpha$ 指定的维固定在相应端点。比较维式时，等号发生在剩余维名上的自由 De Morgan 代数中。零面的正规形没有分量。对任一相容合取 $alpha$，端点代入与 $eta mapsto alpha and eta$ 互逆地识别剩余维名上的面格与 $alpha$ 下方的主理想，故面等式也可逐正规形分量比较。CCHM 的维同余在单个合取上就是端点代入的核，在析取上取同余的交。在分配的同余格中，若将已有约束与新面限制合取，所得同余就是二者的并，因为对正规形分配后，每个新分量将两个端点赋值合并，冲突分量对应全同余。这给出 @cubical-shadow-equality 的维判断与 CCHM 上下文同余的对应。@cchm

对任意维赋值 $d$，将 $Gamma$ 中的每个维名送到 $bb(I)(N_(Delta))$。由自由性，$d$ 在维式中逐生成元代入，在面格中将 $(i=epsilon)$ 送到 $(d(i)=epsilon)$。这里后一表达式用 $e_1$ 的定义计算。若
$ mu_(Delta) ≤ mu_(Gamma)[d], $ <cubical-admissible-mask>
则 $d$ 保持两种局部等式。证明先固定源约束的任一相容正规形分量 $alpha$。因 $mu_(Gamma)[d]|_(alpha)=1_(bb(F))$，将 $mu_(Gamma)$ 展开后至少有一个目标分量 $beta$ 在 $d$ 与 $alpha$ 的相继作用下变成顶元。这里 $1_(bb(F))$ 的唯一极大正规形分量是空合取，所以有限析取为顶元时至少一项为顶元。又 $(r=epsilon)=1_(bb(F))$ 蕴含 $r=epsilon$ 于自由维代数。对 $epsilon=1$，将 $r$ 写成带正负生成元的析取正规形，再经 $e_1$ 只会将冲突合取变为零面，将空合取变为顶元。得到顶元说明原式含空合取。对 $epsilon=0$，先取反再使用同一论证。因此 $d$ 沿 $alpha$ 特化后满足 $beta$ 的全部端点赋值，目标的局部等式可代入剩余维而成立。若 $d,d'$ 在每个源分量上逐维相等，从自由代入的同余性可得 $r[d] equiv_(Delta) r[d']$ 及 $phi[d] equiv_(Delta) phi[d']$。以上检验仅涉及维与面的有限代数。

若有限族 $(phi_(j))$ 覆盖 $Gamma$，即 $mu_(Gamma) ≤ ⋁_(j) phi_(j)$，则每个源正规形分量 $alpha$ 满足某个 $phi_(j)|_(alpha)=1_(bb(F))$。因而在各 $Gamma . phi_(j)$ 上分别成立的维与面等式在 $Gamma$ 上成立。空族覆盖恰好对应 $mu_(Gamma)=0_(bb(F))$。

=== 结构推导的生成元与方程

相继式语法保留恒等、复合和到空上下文的唯一结构推导。复合满足单位律与结合律。结构表达式 $rho:Delta arrow Gamma$ 有一个维赋值 $d_(rho)$。它通过结构构造递归计算，恒等使用原维名，复合使用代数代入。项操作和面操作保持旧维分量，维投影忘掉末维，维截面把末维赋为给定维式，维提升把新维赋为源中的新维名。因而计算 $d_(rho)$ 只读取结构构造及维式。下文 $r[rho],phi[rho]$ 分别表示上述代数代入。类型或项的 $X[rho]$ 是显式再索引节点，满足恒等与复合律。

项扩张使用投影 $pi_(A):Gamma . A arrow Gamma$、末项 $q_(A):A[pi_(A)]$、截面 $s_(t):Gamma arrow Gamma . A$ 和提升 $rho^(+A):Delta . A[rho] arrow Gamma . A$。维扩张相应地使用 $pi_(i):Gamma . i arrow Gamma$、末维 $i$、截面 $s_(r):Gamma arrow Gamma . i$ 和提升 $rho^(+i):Delta . j arrow Gamma . i$，其中 $j$ 新鲜。对这两类扩张，统一写 $b$ 为末声明，$q_(b)$ 为末分量，$b'$ 为再索引后扩张，$z$ 为合适的项或维式。规定
$
  pi_(b) compose s_(z) &∼ csId, & q_(b)[s_(z)] &∼ z, \
  pi_(b) compose rho^(+b) &∼ rho compose pi_(b'), & q_(b)[rho^(+b)] &∼ q_(b'), \
  tau &∼ (pi_(b) compose tau)^(+b) compose s_(q_(b)[tau])
       && (tau:Delta arrow Gamma . b).
$ <cubical-pair-laws>
其中关于维分量的等式是维赋值计算的代数等式。其余方程在结构或项判断中使用。写 $⟨rho,z⟩=rho^(+b) compose s_(z)$，由这些方程得到配对的两个分量和逐分量唯一性。

面扩张 $Gamma . phi$ 使用投影 $pi_(phi):Gamma . phi arrow Gamma$。若 $rho:Delta arrow Gamma$ 且 $phi[rho] equiv_(Delta) 1_(bb(F))$，有结构推导 $csFac_(phi)(rho):Delta arrow Gamma . phi$，其维赋值与 $rho$ 相同。顶元条件是一条代数旁条件。定义此构造的方程为
$
  pi_(phi) compose csFac_(phi)(rho)&∼rho, \
  csFac_(phi)(pi_(phi) compose tau)&∼tau
                 quad (tau:Delta arrow Gamma . phi).
$ <cubical-face-factor>
所有结构构造均满足 @cubical-admissible-mask。恒等、投影、维截面与项截面的检查直接使用其维赋值，复合使用局部面判断的稳定性。维提升把目标新增维送到源中的新鲜维名，原约束只使用旧维名。项提升沿用旧赋值。对面因子化，旁条件正是旧约束之外需要的新增约束。这也保证 @cubical-face-factor 第二行的因子化有定义。结构等式保持维赋值逐分量局部相等。配对的重构重新插入原末分量，面因子化保持同一个赋值，项分量的转换保持原维赋值。这使代数旁条件对结构等式下的参数代表元无关。

面提升和有效面截面是派生构造。记 $phi'=phi[rho]$，则
$
  rho^(+phi)&=csFac_(phi)(rho compose pi_(phi')):
                        Delta . phi' arrow Gamma . phi, \
  pi_(phi) compose rho^(+phi)&∼rho compose pi_(phi'), \
  s_(phi)&=csFac_(phi)(csId_(Gamma)):Gamma arrow Gamma . phi
                        quad "若" quad phi equiv_(Gamma) 1_(bb(F)).
$ <cubical-face-lift>
第一式的旁条件在 $Delta . phi'$ 中由其末面满足。面投影具有唯一因子化性质，故它是单态射，提升的方块是拉回。具体地，当结构推导到 $Gamma . phi$ 与到 $Delta$ 在 $Gamma$ 上符合时，后一个推导将 $phi'$ 送到顶元，从而唯一落在 $Delta . phi'$。项扩张及维扩张的相应拉回泛性质由 @cubical-pair-laws 的逐分量唯一性得到。

==== 分量重构 <cubical-components>

*引理。* 给定源上下文，结构推导由以下数据依目标望远镜唯一确定。项声明记录一个沿已重构前缀再索引后良类型的项模局部等式。维声明记录一个源中的维式模 @cubical-shadow-equality。面声明检查累积前缀所给的维赋值使该面成为局部顶元。面声明的通过条件由先前分量确定。

空目标的结构推导唯一。项或维目标在前缀上用 $⟨rho,z⟩$ 扩张。分量相同的两条扩张由 @cubical-pair-laws 的最后一式相等。面目标则用 @cubical-face-factor，目标面在源成立时存在唯一的提升。按长度归纳即得引理。它在相继式语法内部成立。对 CCHM 的并行替换，使用完全相同的三种前缀条件，特别是 $Delta arrow Gamma . phi$ 正好是 $Delta arrow Gamma$ 且 $phi$ 的像为局部顶元，元组只记录项与维。于是结构推导可以逐分量读出或重构。两个面代数与维代数旁条件的保持和反映均由 @cubical-shadow-equality 及赋值的计算给出。关于项分量的保持和反映交由项翻译的归纳。

==== 基本步分解 <cubical-basic-steps>

称三类末投影、项及维截面、有效面截面，以及这些映射沿任意有限混合后缀的逐声明提升为*基本结构步*。每种提升保持恒等和复合，证明是比较投影与末分量，面扩张只需比较投影。配对或因子化也与复合相容。特别地，若 $z$ 为项或维式，第一行成立。若 $phi$ 在 $Gamma$ 成立，第二行成立。
$
  s_(z) compose rho &∼ rho^(+b) compose s_(z[rho]), \
  s_(phi) compose rho &∼ rho^(+phi) compose s_(phi[rho]).
$ <cubical-lift-compose>

*引理。* 每条结构推导模上述结构等式都是基本结构步的复合。到空上下文的箭头等于依次投影。项或维末声明由 @cubical-pair-laws 重构，得到一个截面后接前缀推导的提升。对末面，从 $tau:Delta arrow Gamma . phi$ 取 $rho=pi_(phi) compose tau$。其旁条件使 $s_(phi[rho])$ 有定义，且
$ tau ∼ rho^(+phi) compose s_(phi[rho]). $
这由投影后的等式和 @cubical-face-factor 的唯一性得到。每种情况下，前缀目标的长度减少。依次分解前缀，并用提升保持复合，即得结论。

=== 面限制的典型结构比较

由 @cubical-components 可直接核对下列上下文同构。两条互逆映射的项与维分量由对应的变量给出，附带的面因子化由局部顶元条件唯一确定。
$
  Gamma . 1_(bb(F)) &≅ Gamma, \
  Gamma . phi . psi &≅ Gamma . (phi and psi), \
  (Gamma . i) . phi &≅ (Gamma . phi) . i
                          quad "当" quad i "不出现于" phi, \
  (Gamma . i) . (i=epsilon) &≅ Gamma
                          quad (epsilon in {0,1}).
$ <cubical-face-contexts>
第三式沿维投影使用 $phi$。最后一式从右向左先取维截面 $s_(epsilon)$，再作面因子化，从左向右依次作面投影和维投影。第一方向复合后基底不变，另一复合还用受限上下文中的维等式 $i equiv epsilon$ 恢复末维。若 $mu_(Gamma) and phi≤psi$，投影 $Gamma . phi arrow Gamma$ 因子化为 $Gamma . phi arrow Gamma . psi arrow Gamma$。这给出按面蕴含收缩使用域的结构映射。

当 $phi$ 位于 $Gamma . i$ 时，定义 $forall i . phi$ 为将两个末维端点原子送到零面、其余各原子保持的格代入。它独立于 $i$，且 $forall i . phi≤phi$。因此 $(Gamma . forall i . phi) . i$ 也有到 $(Gamma . i) . phi$ 的结构映射。对旧维赋值作新鲜维提升时，$forall$ 的再索引交换可逐原子验证，新维端点在两个方向都被送到零面。以上结构比较给出 CCHM 引理 3 及维端点限制所需的显式替换。@cchm
