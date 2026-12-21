import CubicalSignatureMixedFramePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeProfileMotionReadback

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open SignatureMixedFramePullbacks (constantLine)

universe u

variable {N S E F J : Context.{u}} (h : NamedLine N E)
  (domain : Map S N) (chart : Map E F) (over : Map F J)
  (lexicalStart : Map N E) (start : Map S F)
  (sameStart : (domain.thenMap lexicalStart).thenMap chart = start)
  (fixed : h.map (chart.thenMap over) = constantLine (lexicalStart.thenMap (chart.thenMap over)))

/-- Read the whole line in the geometric chart and retain the complete
    prescribed exterior profile at every generalized cube. -/
def read : RelativeMapHomotopy (start.thenMap over) over where
  line point := chart.apply (h.value (domain.apply point))
  natural point sub := (chart.natural _ sub.lift).trans
    (congrArg chart.apply ((h.natural (domain.apply point) sub).trans (congrArg h.value (domain.natural point sub))))
  lineAt point := (congrArg (fun line : NamedLine N J => line.value (domain.apply point)) fixed).trans
    (congrArg (fun name : Map S F => J.restrict (over.apply (name.apply point)) CubeSub.weaken) sameStart)

theorem endpoint (side : Bool) : ((read h domain chart over lexicalStart start sameStart fixed).atEnd side).value =
    (domain.thenMap (h.endpoint side)).thenMap chart :=
  Map.equal_of_apply_eq fun point => (chart.natural _ (CubeSub.close side)).trans
    (congrArg chart.apply (h.end_at (domain.apply point) side))

theorem starts (atStart : h.endpoint false = lexicalStart) :
    ((read h domain chart over lexicalStart start sameStart fixed).atEnd false).value = start :=
  (endpoint h domain chart over lexicalStart start sameStart fixed false).trans
    ((congrArg (fun name => (domain.thenMap name).thenMap chart) atStart).trans sameStart)

section Change

variable {N' S' E' F' J' : Context.{u}} (next : NamedLine N' E') (newDomain : Map S' N')
  (newChart : Map E' F') (newOver : Map F' J') (newLexicalStart : Map N' E') (newStart : Map S' F')
  (newSameStart : (newDomain.thenMap newLexicalStart).thenMap newChart = newStart)
  (newFixed : next.map (newChart.thenMap newOver) = constantLine (newLexicalStart.thenMap (newChart.thenMap newOver)))
  (lexicalDomain : Map N N') (physicalDomain : Map S S')
  (lexicalMove : Map E E') (physicalMove : Map F F')

include fixed newFixed in
/-- Exact lexical naturality and the two literal chart squares imply
    exact physical naturality, including the freshly opened dimension. -/
theorem natural
    (domainSquare : domain.thenMap lexicalDomain = physicalDomain.thenMap newDomain)
    (chartSquare : chart.thenMap physicalMove = lexicalMove.thenMap newChart)
    (lineSquare : h.map lexicalMove = next.substitute lexicalDomain) {d : Nat} (point : S.At d) :
    physicalMove.apply ((read h domain chart over lexicalStart start sameStart fixed).line point) =
      (read next newDomain newChart newOver newLexicalStart newStart newSameStart newFixed).line (physicalDomain.apply point) :=
  (congrArg (fun map : Map E F' => map.apply (h.value (domain.apply point))) chartSquare).trans
    ((congrArg newChart.apply (congrArg (fun line : NamedLine N E' => line.value (domain.apply point)) lineSquare)).trans
      (congrArg (fun q => newChart.apply (next.value q)) (congrArg (fun map : Map S N' => map.apply point) domainSquare)))

end Change
end NatCubical.Glue.Sections.SignatureNativeProfileMotionReadback
