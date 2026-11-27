#import "notation.typ": *

= 上下文路径与同伦等价 <context-homotopy>

记 $cal(C)_(T)$ 为依赖 $lambda$ 一侧的上下文范畴，$cal(C)_(S)$ 为相继式一侧的上下文范畴。两者的对象都是有限依赖上下文的判断等价类。前者的态射是同时替换，后者的态射是显式结构推导，分别按各自的判断等式取商。以下路径构造在任一侧的 CwF 中递归执行。相继式中采用 $refl$ 右规则以及由等同性左规则和一次显式切导出的 $J$，其反身计算来自主切转换。依赖积用于处理路径归纳中的附加参数。

== 望远镜路径及其消去 <path-telescope>

对上下文 $Gamma$ 构造路径上下文 $P_(Gamma)$、端点 $s_(Gamma), t_(Gamma) : P_(Gamma) arrow Gamma$ 和反身映射 $r_(Gamma) : Gamma arrow P_(Gamma)$，满足 $s_(Gamma) r_(Gamma) = t_(Gamma) r_(Gamma) = id_(Gamma)$。同时构造望远镜的路径归纳。给定 $C in Ty(P_(Gamma))$ 和 $d in Tm(Gamma, C[r_(Gamma)])$，有
$ J_(Gamma)(C,d) in Tm(P_(Gamma), C), quad
  J_(Gamma)(C,d)[r_(Gamma)] = d. $ <telescope-j>

涉及语法的等号在对应的判断等式商上取值。空上下文 $1$ 的路径上下文取 $1$，端点、反身映射和消去取恒等。

归纳步之前，先导出附加参数版本。令 $Theta$ 为 $P_(Gamma)$ 上的有限望远镜，$r_(Gamma)^(+Theta)$ 为 $r_(Gamma)$ 沿它的逐声明提升。给定 $C$ 于 $P_(Gamma) . Theta$ 和 $d:C[r_(Gamma)^(+Theta)]$，先将 $Theta$ 的变量用依赖积抽象，用 @telescope-j 消去，再将所得函数应用于 $Theta$ 的通用变量。由于依赖积的形成与再索引相容，分支 $lambda^(Theta) d$ 的类型为 $(Pi_(Theta) C)[r_(Gamma)]$。沿 $r_(Gamma)^(+Theta)$ 取值依次使用 $J_(Gamma)$ 的反身计算与逐个 $Pi beta$，得到 $d$。空 $Theta$ 对应原来的消去。

这一消去也可产生一个指定望远镜的截面。按目标声明逐个构造分量，每次用已经得到的分量实例化下一声明的类型。先前分量的反身计算把下一分量的分支类型转换为给定的对角分支类型，因此新分量也满足反身计算。

现设 $A in Ty(Gamma)$。把 $P_(Gamma)$ 的通用元素记作 $p$，其端点简写为 $s(p), t(p)$。用 @telescope-j 在动机 $Pi_(a : A[s_(Gamma)]) A[t_(Gamma)]$ 中消去，对角分支取恒等函数，定义
$ tr_(A)(p,a) : A[t_(Gamma)],
  quad tr_(A)(r_(Gamma)(x),a) = a. $
这里 $x$ 表示 $Gamma$ 的全部分量。在 $P_(Gamma)$ 后扩张三个声明，定义
$ P_(Gamma . A) =
  (p : P_(Gamma), a : A[s_(Gamma)], b : A[t_(Gamma)],
  e : Id_(A[t_(Gamma)])(tr_(A)(p,a),b)). $ <path-context-extension>
记号 $p : P_(Gamma)$ 表示整个望远镜，出现在后续声明中的类型沿相应投影弱化。端点与反身映射分别为
$ s_(Gamma . A)(p,a,b,e) &= (s(p),a), \
  t_(Gamma . A)(p,a,b,e) &= (t(p),b), \
  r_(Gamma . A)(x,a) &= (r_(Gamma)(x),a,a,refl_(a)). $
运输的反身计算使最后一个元组良类型，两个端点等式由元组投影计算得到。

取动机 $C$ 于 $P_(Gamma . A)$ 和给定对角分支 $d$ 于 $Gamma . A$。沿 $r_(Gamma)$ 提升到后三个声明，限制后的动机位于 $x : Gamma, a,b : A(x), e : Id_(A(x))(a,b)$。以 $Gamma$ 为参数上下文，对 $e$ 用原始类型的 $J$，用 $d$ 作反身分支。这样得到 $C$ 在 $r_(Gamma)$ 上的完整截面。再用带 $a,b,e$ 参数的 $J_(Gamma)$ 消去，得到 $J_(Gamma . A)(C,d)$。沿 $r_(Gamma . A)$ 限制后，先由带参数的计算式回到 $r_(Gamma)$ 上的截面，再由原始 $J beta$ 得到 $d$。递归只使用 $Pi$ 与 $Id$ 的规则。上述构造是上下文等同性与扩展路径归纳的一种具体写法。@gambino-garner @kapulkin-lumsdaine

为了在给定端点下读取路径分量，将 $P_(Gamma)$ 的全部端点声明移到路径声明之前。每个端点类型只依赖该端点先前的分量，每个路径声明只依赖端点和先前的路径分量，所以重排尊重依赖。它与逆重排是逐变量给出的互逆替换。写
$ P_(Gamma) ≅ (x : Gamma, y : Gamma, I_(Gamma)(x,y)) $
表示这个选定的上下文同构。$I_(Gamma)(x,y)$ 是末尾的路径望远镜，在端点 $f,g : Delta arrow Gamma$ 下的实例由逐声明再索引得到。这一写法同样适用于空上下文，此时路径望远镜为空。

例如取 $Gamma = (u : cal(U), a : upright("El")(u))$。在端点 $(u,a)$ 与 $(v,b)$ 之间，路径望远镜先给出 $p : Id_(cal(U))(u,v)$，再给出 $e : Id_(upright("El")(v))(tr_(upright("El"))(p,a), b)$。相继式一侧的第二个判断使用由等同性左规则和切定义的运输。

== 从路径到要反演的替换 <weak-equivalences>

给定平行替换 $f,g : Delta arrow Gamma$，定义 $f ∼_(h) g$ 表示存在 $H : Delta arrow P_(Gamma)$ 使 $s_(Gamma) H = f$ 且 $t_(Gamma) H = g$。等价地，$H$ 的路径分量给出 $I_(Gamma)(f,g)$ 的一个截面。相继式一侧的分量都是该侧自身的相继式证明等价类。

反身性由 $r_(Gamma) f$ 给出。对称性在 $P_(Gamma)$ 上向 $I_(Gamma)(t,s)$ 作望远镜消去，取对角反身截面为分支。传递性以 $z : Gamma$ 和 $q : I_(Gamma)(t,z)$ 为参数，向 $I_(Gamma)(s,z)$ 作消去。在对角上前两个端点一致，分支直接取 $q$。将这些构造沿给定路径替换即得到取逆和复合。前复合是将 $H$ 再索引。对于后复合 $u : Gamma arrow Lambda$，在 $P_(Gamma)$ 上向 $I_(Lambda)(u s, u t)$ 作消去，分支取 $u(x)$ 的反身截面，再沿 $H$ 实例化。因此 $∼_(h)$ 是与两侧复合相容的等价关系。

对任一侧的 $cal(C)$，用 $W$ 表示如下宽子范畴。它的对象是全部上下文，箭头是具有双侧同伦逆的替换。给定 $f : Gamma arrow Delta$，其标记条件为
$ f in W quad
  ⇔ quad
  exists g : Delta arrow Gamma, quad
  g f ∼_(h) id_(Gamma) quad "且" quad f g ∼_(h) id_(Delta). $ <marking>
这个条件恰是 $f$ 在同伦商 $cal(C) \/ (∼_(h))$ 中成为同构。因为 $∼_(h)$ 与替换复合相容，商范畴有定义，商函子在每个同态集上满射，所以两个方向均成立。于是 $W$ 是商函子下同构的原像，包含恒等及同构并对复合封闭。我们由此分别得到 $(cal(C)_(S),W_(S))$ 与 $(cal(C)_(T),W_(T))$。

== 一阶检验 <ordinary-localization>

反身映射 $r_(Gamma)$ 属于 $W$。其候选逆为 $s_(Gamma)$，且 $s_(Gamma) r_(Gamma) = id_(Gamma)$。另一侧在 $P_(Gamma)$ 上向
$ I_(P_(Gamma))(r_(Gamma) s_(Gamma), id_(P_(Gamma))) $
作望远镜消去。在 $r_(Gamma)$ 上，两端都是 $r_(Gamma)$，取其反身截面为分支，得到 $r_(Gamma) s_(Gamma) ∼_(h) id_(P_(Gamma))$。因此任一反演 $W$ 的普通函子 $K$ 都满足 $K(s_(Gamma))=K(t_(Gamma))$，因为两者与可逆的 $K(r_(Gamma))$ 复合都得恒等。给定 $H$ 表示 $f ∼_(h) g$，这就推出 $K(f)=K(g)$。于是 $K$ 唯一经 $cal(C) \/ (∼_(h))$ 分解。商函子本身反演 $W$，故该商是普通局部化 $cal(C)[W^(-1)]$。
