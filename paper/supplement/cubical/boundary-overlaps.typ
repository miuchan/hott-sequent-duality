#let base = math.op("base")
#let loop = math.op("loop")

== 圆周主切的边界重叠 <cubical-boundary-overlaps>

Cohen、Coquand、Huber 与 Mörtberg 的立方圆周规则具有两种涉及边界的主切重叠。它把 $loop(r):S^(1)$ 定义在维度表达式 $r$ 上，且有 $loop(0) ≡ loop(1) ≡ base$。消去数据含基点分支 $b$ 和以 $b,b$ 为端点的依赖路径 $l$，沿环路的消去计算为 $g(loop(r)) ≡ l r$。圆周还有齐次组合构造 $upright("hcomp")$，消去它时使用动机中的 $upright("comp")$，动机沿填充 $v$ 再索引。@cchm

把基点与环路的消去写成主切，类型分别由点分支和 $l r$ 给出。齐次组合主切为
$ E_(D)(upright("hcomp")^(i)[phi ↦ u] u_(0))
    ∼ upright("comp")_(C[v\/x])^(i)[phi ↦ E_(D^(↑))(u)] E_(D)(u_(0)), $
其中 $v$ 为圆周上的填充，$D^(↑)$ 是沿新维度弱化的数据，侧面上的限制隐含在该分支的上下文中。对 $r=0,1$，先化简 $loop(r)$ 再切得到 $b$，直接作环路切得到 $l r$，由依赖路径的端点等式也得到 $b$。在 $phi$ 为全体面时，填充边界给出 $v[1\/i] ≡ u[1\/i]$，对齐结果的依赖类型。先化简齐次组合再切得到 $E_(D)(u[1\/i])$，先作组合切再用组合的全体面等式得到 $E_(D^(↑))(u)[1\/i]$。因此该重叠要求交换消去与维度端点代入。相应的交换由 @cubical-circle-exchange 给出。
