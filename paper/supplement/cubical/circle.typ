#let ccBase = math.op("base")
#let ccLoop = math.op("loop")
#let ccPath = math.op("Path")
#let ccComp = math.op("comp")
#let ccHcomp = math.op("hcomp")
#let ccTy = math.op("Ty")

== 立方圆周的三个主切 <cubical-circle>

采用 CCHM §9.2 的立方圆周。$S^(1)$ 是闭类型，$ccBase : S^(1)$ 是闭项。给定维度表达式 $r : bb(I)$，有 $ccLoop(r) : S^(1)$，并规定 $ccLoop(0) ≡ ccLoop(1) ≡ ccBase$。给定面 $phi$ 于 $Gamma$，取新维度 $i$，以 $u$ 表示 $Gamma bar.v phi, i : bb(I)$ 中的 $S^(1)$ 项。若 $u_(0) : S^(1)$ 于 $Gamma$ 且 $u_(0)|_(phi) ≡ u[0\/i]$，则加入齐次组合项
$ ccHcomp^(i)[phi ↦ u] u_(0) : S^(1). $
它在 $phi$ 上等于 $u[1\/i]$，其生成等式是全体面上的计算 $ccHcomp^(i)[1_(bb(F)) ↦ u]u_(0) ≡ u[1\/i]$。任意面的等式由限制到该面并使用再索引交换得到。$S^(1)$ 的一般组合取此齐次组合，因为圆周类型沿组合方向恒定。@cchm

给定动机 $C in ccTy(Gamma . S^(1))$，用 $pi_(i) : (Gamma,i:bb(I)) arrow Gamma$ 表示维度投影。消去数据 $D$ 包含 $C$、基点分支 $b : C[s_(ccBase)]$ 和一条依赖路径
$ l : ccPath^(i) (C[⟨pi_(i), ccLoop(i)⟩]) b b. $
两端的类型由 $ccLoop(0) ≡ ccLoop(1) ≡ ccBase$ 对齐。这里 $⟨pi_(i), ccLoop(i)⟩$ 是向 $Gamma . S^(1)$ 的扩张，$l r$ 是该路径在 $r$ 处的值。因此 $l r : C[s_(ccLoop(r))]$。

写 $v$ 为齐次组合的填充，即 $Gamma,i:bb(I)$ 中的圆周项
$ v = ccHcomp^(j)[phi ↦ u[(i and j)\/i], (i=0) ↦ u_(0)]u_(0), $ <cubical-circle-fill>
其中 $j$ 新鲜，$u_(0)$ 弱化到相应上下文。两条侧面的交叉处，$i=0$ 使第一条侧面等于 $u[0\/i]$，由前提等于 $u_(0)$。在 $j=0$ 两条侧面也都与 $u_(0)$ 相容。由全体面的计算及维度代入得到
$ v[0\/i] &≡ u_(0),   v[1\/i] &≡ ccHcomp^(i)[phi ↦ u]u_(0),   v|_(phi) &≡ u. $ <cubical-circle-fill-faces>
第二式使用 $1 and j=j$，并在侧面系统中略去空面、改名绑定方向。这些展开只用齐次组合与面系统的规则。

相继式侧设主假设圆周左规则 $Gamma . S^(1) tack.r H_(D) : C$，任意主证明的消去写作 $E_(D)(t)=H_(D)[s_(t)]$。令 $D^(↑)$ 表示沿 $pi_(i)$ 弱化的消去数据。$D^(↑)|_(phi)$ 还沿 $Gamma bar.v phi,i:bb(I) arrow Gamma,i:bb(I)$ 限制。三个主切为
$ H_(D)[s_(ccBase)] &∼ b,
  & H_(D)[s_(ccLoop(r))] &∼ l r, \
  H_(D)[s_(ccHcomp^(i)[phi ↦ u]u_(0))]
    &∼ ccComp^(i)_(C[⟨pi_(i),v⟩]) [phi ↦ E_(D^(↑)|_(phi))(u)] E_(D)(u_(0)). $ <cubical-circle-cuts>
最后一式中，$i$ 绑定于动机再索引和侧面分支。由 @cubical-circle-fill-faces，组合的初值 $E_(D)(u_(0))$ 在 $i=0$ 处具有所需类型，侧面分支在 $phi$ 上具有沿 $v$ 再索引的类型。其初端与初值的限制相等，使用 $u_(0)|_(phi)≡u[0\/i]$ 和消去的结构交换。终值的类型为 $C[s_(ccHcomp^(i)[phi ↦ u]u_(0))]$。依赖 $lambda$ 侧的计算式将每个 $H_(D)[s_(t)]$ 和 $E_(D)(t)$ 写作在 $t$ 上作圆周消去。@cchm

对混合结构步 $rho : Delta arrow Gamma$，左规则使用提升交换
$ H_(D)[rho^(+S^(1))] ∼ H_(D[rho]). $ <cubical-circle-exchange>
动机沿项提升再索引，$b,l$ 沿 $rho$ 再索引。结合截面与提升的复合律，得 $E_(D)(t)[rho]∼E_(D[rho])(t[rho])$。点构造沿终态射弱化，路径构造按 $ccLoop(r)[rho]∼ccLoop(r[rho])$ 交换。对于齐次组合，取 $j$ 在 $Delta$ 中新鲜，沿 $rho$ 的维度提升及其面限制 $rho^(+i,phi):(Delta bar.v phi[rho]),j:bb(I) arrow (Gamma bar.v phi),i:bb(I)$ 再索引侧面分支，得到
$ (ccHcomp^(i)[phi ↦ u]u_(0))[rho] ∼
     ccHcomp^(j)[phi[rho] ↦ u[rho^(+i,phi)]]u_(0)[rho]. $
填充 @cubical-circle-fill 同样交换，因为提升在新维度上取对应的新名字，连接代入和两条侧面随该提升逐分量再索引。组合的动机映射 $⟨pi_(i),v⟩$ 则由扩张的复合律再索引。因此 @cubical-circle-cuts 的类型与右端均随混合结构步再索引。若 $rho$ 把 $r$ 送到端点或把 $phi$ 送到全体面，所得等式由以下重叠对齐。

对 $r=epsilon$ 且 $epsilon$ 为 $0$ 或 $1$，先化简 $ccLoop(epsilon)$ 再切，得到 $b$。先作环路主切，得到 $l epsilon$，路径端点式也将它化为 $b$。当 $phi$ 为全体面时，先化简齐次组合再切，得到 $E_(D)(u[1\/i])$。先作组合主切并用组合的全体面等式，得到 $E_(D^(↑))(u)[1\/i]$。由 @cubical-circle-exchange 和 $pi_(i)$ 与端点截面的复合律，后者等于 $E_(D)(u[1\/i])$。此时填充在全体面上等于 $u$，两个结果的依赖类型也相同。面限制将同一检验用于任意侧面。
