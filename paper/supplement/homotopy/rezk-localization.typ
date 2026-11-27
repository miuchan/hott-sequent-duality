#import "notation.typ": *

= Rezk 局部化与严格比较 <rezk-localization>

== 两个无穷范畴的模型

对任一上节的相对范畴 $(cal(C),W)$，定义 Rezk 分类图 $D(cal(C),W)$。设 $[m]$ 为全序范畴 $0 arrow 1 arrow dots arrow m$。记 $w(cal(C)^([m]))$ 为如下范畴。对象是函子 $[m] arrow cal(C)$，箭头是各分量属于 $W$ 的自然变换。取普通神经 $N$，定义
$ D(cal(C),W)_(m,n) =
    N(w(cal(C)^([m])))_(n). $ <rezk-diagram>
也就是说，$(m,n)$ 单形是交换矩形 $[m] times [n] arrow cal(C)$，纵向箭头在 $W$ 中，横向箭头是任意替换。两个方向的面与退化由序数范畴中的预合成给出。这个公式分别作用于两侧各自的上下文与标记。@rezk

选定同一个函子式纤维替换 $RC$，它取在 Rezk 的完全 Segal 空间模型结构中。令 $X = RC D(cal(C),W)$，并取第一行 $(i_(1)^* X)_(m) = X_(m,0)$。Joyal 与 Tierney 的定理 4.11 使第一行成为拟范畴并给出与完全 Segal 空间的模型比较。我们定义
$ cal(S)_(bb(H))^(infinity) &= i_(1)^* RC D(cal(C)_(S),W_(S)), \
  cal(L)_(bb(H))^(infinity) &= i_(1)^* RC D(cal(C)_(T),W_(T)). $ <quasicategories>
这里纤维替换可以用完全 Segal 空间模型结构的函子式分解取得。$D$ 的第一行是 $N cal(C)$，故自然的替换映射给出
$ ell : N cal(C) arrow i_(1)^* RC D(cal(C),W). $
在 Joyal–Tierney 的伴随 $p_(1)^* tack.l i_(1)^*$ 中，$ell$ 的伴随态射由 $p_(1)^* N cal(C) arrow D(cal(C),W) arrow X$ 给出。第一步在纵向插入恒等箭头，第二步是纤维替换映射。Rezk 神经的局部化定理识别这一态射所对应的 $ell$ 为 $N cal(C)$ 对 $W$ 的无穷范畴局部化。具体地，对任意无穷范畴 $E$，沿 $ell$ 预合成给出等价
$ Fun(i_(1)^* RC D(cal(C),W), E) tilde.eq
  Fun_(W)(N cal(C), E), $
右侧是将 $W$ 中每一箭头送到等价的函子所张成的全子范畴。因此完全 Segal 空间提供一个模型，第一行提供另一个同一局部化的模型。@rezk @mazel-gee @joyal-tierney

两边的同伦范畴均可用 @ordinary-localization 的显式商计算。事实上，取普通范畴 $B$ 的神经为目标。从拟范畴向 $N B$ 的函子经其同伦范畴分解，故无穷局部化的泛性质给出同伦范畴的普通局部化泛性质。完全 Segal 空间模型还给出映射空间。对由 $ell$ 表示的上下文 $a,b$，取端点映射 $(d_(1),d_(0)) : X_(1) arrow X_(0) times X_(0)$ 在 $(a,b)$ 上的纤维。Reedy 纤维性使该纤维计算相应的同伦纤维，其连通分支正是 $cal(C) \/ (∼_(h))$ 的同态集。

== 严格语法同构诱导的等价

*定理。* @cwf-iso 的严格 CwF 同构诱导
$ F_(infinity) : cal(S)_(bb(H))^(infinity) tilde.eq cal(L)_(bb(H))^(infinity) : G_(infinity). $
用 @quasicategories 的共同选择，$F_(infinity)$ 与 $G_(infinity)$ 在拟范畴的单纯集模型中严格互逆，并与两侧的局部化映射交换。

*证明。* 先检查标记。对严格 CwF 态射 $F$，望远镜长度归纳表明它保持 $P_(Gamma)$、$s_(Gamma),t_(Gamma)$ 和 $r_(Gamma)$，也保持 $J_(Gamma)$ 的动机、分支和计算。这是因为 @path-context-extension 使用的扩张、再索引、运输、$Id$ 和 $refl$，以及消去步骤使用的原始 $J$、$Pi$ 和应用，均由 @cwf-iso 的同构严格保持。端点重排只由变量与结构替换组成，也被严格保持。$G$ 同理。因此两者传送任意同伦见证和 @marking 的逆替换及两条同伦。由 $G F = id$ 与 $F G = id$，得到
$ f in W_(S) ⇔ F(f) in W_(T), $
并得到相对范畴的严格同构。

在 @rezk-diagram 的每个二重次数，对矩形的全部对象与替换后合成 $F$。标记保持保证纵向仍是 $W_(T)$ 箭头，后合成 $G$ 逐对象、逐箭头恢复原矩形。这两个操作与预合成交换，故给出互逆的二单纯映射。共同的函子 $RC$ 和取第一行的函子 $i_(1)^*$ 都保持恒等与复合，所得两个拟范畴映射仍严格互逆。替换映射的自然性给出与两侧 $ell$ 的交换。由无穷局部化的泛性质，这就是相对范畴同构诱导的无穷范畴等价。$square$

特别地，完全 Segal 空间的互逆映射与 $(d_(1),d_(0))$ 相容，从而对任一对对应的上下文，给出两侧端点纤维的单纯集同构。这些纤维计算两侧的派生映射空间。望远镜路径提供语法中的同伦及其高阶等同性，完全 Segal 空间组织形式反演、复合与派生映射空间。无穷范畴的结果针对 @quasicategories 的局部化模型。

#pagebreak(weak: true)
