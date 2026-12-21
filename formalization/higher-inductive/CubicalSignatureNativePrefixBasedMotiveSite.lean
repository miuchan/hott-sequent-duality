import CubicalSignatureNativePrefixBasedContext
import CubicalSignatureNativePrefixTermExpressions

namespace NatCubical.Glue.Sections.SignatureNativePrefixBasedMotiveSite

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context Binder)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism projection indices totals)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixBasedContext (based argument whole reached reflexivity generated)
open SignatureNativePrefixArityLimits (lift)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source term : RawTerm} (read : CodeRead host site source) (start : Endpoint read term)

private abbrev over := projection P.paths

theorem start_index : start.value.thenMap over = read.index := Morphism.ext (funext start.typed)

abbrev arity := based over read.index start.value (start_index read start)

abbrev prior := argument over read.index start.value (start_index read start)

abbrev refl := reflexivity over read.index start.value (start_index read start)

abbrev value := reached over read.index start.value (start_index read start)

abbrev binder : Binder scope.total := .members read.code.name start.member.term.name start.member.atParameter

private abbrev memberSite := site.positiveBinder read.code read.index read.agrees

private abbrev type := (Russell.decodeFibrant read.code.name).family

variable (X : P.models.Obj)

private def startTuple {d : Nat} (point : (site.input.space X).At d) : ((memberSite read).input.space X).At d :=
  ⟨(point, (start.value.map X).apply point), congrArg (fun map => map.apply point) (start.typed X)⟩

private theorem start_tuple_reads {d : Nat} (point : (site.input.space X).At d) :
    ((memberSite read).chart X).apply (startTuple read start X point) =
      start.member.term.name.apply ((site.chart X).apply point) := by
  apply (Russell.decoded.reindexLift read.code.name).ext
  · exact (congrArg (fun map => map.apply (startTuple read start X point))
      (site.positive_chart_old read.code read.index read.agrees X)).trans
        (start.member.atParameter ((site.chart X).apply point)).symm
  · exact (congrArg (fun map => map.apply (startTuple read start X point))
      (site.positive_chart_payload read.code read.index read.agrees X)).trans
        (congrArg (fun map => map.apply point) (start.payload X)).symm

/-- The entire native line is an element of the positive decoded chart
    over the weakened original parameter. -/
private def pathTuple {d : Nat} (probe : ((arity read start).space X).At d) : ((memberSite read).input.space X).At (d+1) :=
  ⟨((site.input.space X).restrict probe.val.1 CubeSub.weaken, probe.val.2),
    (congrArg (fun data => data.val.2) probe.property).trans ((read.index.map X).natural probe.val.1 CubeSub.weaken)⟩

private theorem tuple_lower {d : Nat} (probe : ((arity read start).space X).At d) :
    ((memberSite read).input.space X).restrict (pathTuple read start X probe) (CubeSub.close false) =
      startTuple read start X probe.val.1 :=
  Subtype.ext (Prod.ext (restrict_weaken_close (site.input.space X) probe.val.1 false)
    (congrArg (fun data => data.val.1) probe.property))

private theorem tuple_pull {d e : Nat} (probe : ((arity read start).space X).At d) (sub : CubeSub d e) :
    ((memberSite read).input.space X).restrict (pathTuple read start X probe) sub.lift =
      pathTuple read start X (((arity read start).space X).restrict probe sub) :=
  Subtype.ext (Prod.ext (restrict_weaken_lift (site.input.space X) probe.val.1 sub) rfl)

/-- The lexical motive chart reads the actual opened endpoint and proof
    context. It derives the whole lexical path by decoding the original
    native line at the original argument. -/
def chart : Map ((arity read start).space X) (binder read start).scope where
  apply probe := {
    parameter := (site.chart X).apply probe.val.1
    path := ((memberSite read).chart X).apply (pathTuple read start X probe)
    along := (congrArg (fun map => map.apply (pathTuple read start X probe))
      (site.positive_chart_old read.code read.index read.agrees X)).trans
        ((site.chart X).natural probe.val.1 CubeSub.weaken).symm
    starts := (((memberSite read).chart X).natural (pathTuple read start X probe) (CubeSub.close false)).trans
      ((congrArg ((memberSite read).chart X).apply (tuple_lower read start X probe)).trans
        (start_tuple_reads read start X probe.val.1)) }
  natural probe sub := BasedIdentity.PointedFamily.Based.equal ((site.chart X).natural probe.val.1 sub)
    ((((memberSite read).chart X).natural (pathTuple read start X probe) sub.lift).trans
      (congrArg ((memberSite read).chart X).apply (tuple_pull read start X probe sub)))

theorem chart_old : (chart read start X).thenMap (binder read start).forget =
    ((prior read start).map X).thenMap (site.chart X) := rfl

/-- The chosen chart installs exactly the original source motive scope,
    including its ordinary older locals and its actual external parameters. -/
def opened : Site P.paths (scope.underMotive (binder read start)) where
  input := arity read start
  generated := generated over read.index start.value (start_index read start) site.generated .total .index
  parameter := (prior read start).thenMap site.parameter
  chart := chart read start
  over X := congrArg ((prior read start).map X).thenMap (site.over X)

theorem chart_reflexivity : ((refl read start).map X).thenMap (chart read start X) =
    (site.chart X).thenMap (binder read start).refl := by
  apply Map.equal_of_apply_eq
  intro d point
  refine BasedIdentity.PointedFamily.Based.equal ?_ ?_
  · rfl
  · have named : pathTuple read start X (((refl read start).map X).apply point) =
        ((memberSite read).input.space X).restrict (startTuple read start X point) CubeSub.weaken := Subtype.ext rfl
    exact (congrArg ((memberSite read).chart X).apply named).trans
      ((((memberSite read).chart X).natural (startTuple read start X point) CubeSub.weaken).symm.trans
        (congrArg (fun value => (type read).total.restrict value CubeSub.weaken) (start_tuple_reads read start X point)))

/-- The method context is the actual simultaneous substitution of the
    original start and its reflexive proof. -/
def methodSite : Substitution site (opened read start) :=
  ⟨refl read start, (binder read start).refl, fun X => (chart_reflexivity read start X).symm⟩

def reachedArgument : Morphism (arity read start) (memberSite read).input :=
  lift read.index over (prior read start) (value read start) fun X =>
    (congrArg (fun move => move.map X) (SignatureNativePrefixBasedContext.reached_index
      over read.index start.value (start_index read start))).symm

theorem chart_reached : (chart read start X).thenMap (binder read start).endpoint =
    ((reachedArgument read start).map X).thenMap ((memberSite read).chart X) := by
  apply Map.equal_of_apply_eq
  intro d probe
  have related : ((memberSite read).input.space X).restrict (pathTuple read start X probe) (CubeSub.close true) =
      ((reachedArgument read start).map X).apply probe :=
    Subtype.ext (Prod.ext (restrict_weaken_close (site.input.space X) probe.val.1 true) rfl)
  exact (((memberSite read).chart X).natural (pathTuple read start X probe) (CubeSub.close true)).trans
    (congrArg ((memberSite read).chart X).apply related)

/-- The opened lexical path retains the original full payload in the
    universal decoded family, at every probe of the based arity. -/
theorem chart_proof {d : Nat} (probe : ((arity read start).space X).At d) :
    (Russell.decoded.reindexFamilyMap read.code.name).value.apply (((chart read start X).apply probe).path) =
      (SignatureNativePrefixTermExpressions.nativeObservation (P := P) X).apply probe.val.2 :=
  congrArg (fun map => map.apply (pathTuple read start X probe)) (site.positive_chart_payload read.code read.index read.agrees X)

/-- The same earlier argument and full decoded member determine the
    opened lexical proof name, including both endpoint substitutions. -/
theorem chart_equal_of_read {d : Nat} (probe : ((arity read start).space X).At d)
    (checked : (binder read start).scope.At d)
    (parameter : checked.parameter = (site.chart X).apply probe.val.1)
    (observed : (Russell.decoded.reindexFamilyMap read.code.name).value.apply checked.path =
      (SignatureNativePrefixTermExpressions.nativeObservation (P := P) X).apply probe.val.2) :
    (chart read start X).apply probe = checked := by
  refine BasedIdentity.PointedFamily.Based.equal parameter.symm ?_
  apply (Russell.decoded.reindexLift read.code.name).ext
  · exact (((chart read start X).apply probe).along).trans
      ((congrArg (fun value => scope.total.restrict value CubeSub.weaken) parameter.symm).trans checked.along.symm)
  · exact (chart_proof read start X probe).trans observed.symm

/-- The entire interpreted contraction is the actual contraction of the
    opened lexical argument, on the same path axis and original parameter. -/
theorem chart_contraction {d : Nat} (probe : ((arity read start).space X).At d) :
    (chart read start X).apply
      (((SignatureNativePrefixBasedContext.contraction over read.index start.value (start_index read start)).map X).apply probe) =
        (binder read start).pointed.contraction ((chart read start X).apply probe) := by
  let contract := SignatureNativePrefixBasedContext.contraction over read.index start.value (start_index read start)
  refine BasedIdentity.PointedFamily.Based.equal ((site.chart X).natural probe.val.1 CubeSub.weaken).symm ?_
  let A := site.input.space X
  have named : pathTuple read start X ((contract.map X).apply probe) =
      ((memberSite read).input.space X).restrict (pathTuple read start X probe) (Connection.diagonal d) := by
    apply Subtype.ext
    apply Prod.ext
    · exact ((A.compose probe.val.1 CubeSub.weaken (Connection.diagonal d)).trans
        (A.compose probe.val.1 CubeSub.weaken CubeSub.weaken).symm).symm
    · rfl
  exact (congrArg ((memberSite read).chart X).apply named).trans
    (((memberSite read).chart X).natural (pathTuple read start X probe) (Connection.diagonal d)).symm

end
end NatCubical.Glue.Sections.SignatureNativePrefixBasedMotiveSite
