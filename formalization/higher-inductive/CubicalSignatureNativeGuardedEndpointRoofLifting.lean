import CubicalSignatureNativeRawRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativeGuardedEndpointRoofLifting

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow category forget adjoin TerminalFibres)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeRawTapeCompiler (Head Represented ResolvedEndpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open SignatureCocycleNerveInitiality (Contraction)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths}
  {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion)

def CoveredAt (X : P.models.Obj) : Prop :=
  ∀ {d : Nat} (point : (rule.input.space X).At d), rule.face.Holds ((rule.parameter.map X).apply point)

def ThinAt (X : P.models.Obj) : Prop :=
  ∀ {d : Nat} (point : (rule.input.space X).At d), ¬ rule.face.Holds ((rule.parameter.map X).apply point) →
    ∀ {first next : (entry.family X).family.total.At d},
      (entry.family X).family.projection.apply first = (rule.result.map X).apply point →
      (entry.family X).family.projection.apply next = (rule.result.map X).apply point → first = next

theorem covered_before {A X : P.models.Obj} (f : P.models.Hom A X) (covered : CoveredAt rule X) : CoveredAt rule A := by
  intro d point
  have same := congrArg (fun map => map.apply point) (rule.parameter.natural f)
  exact same.symm ▸ covered ((rule.input.change f).apply point)

def boundaryModel (X : P.models.Obj) (covered : CoveredAt rule X) : Model rule where
  old := X
  value := ⟨fun point => (rule.boundary.map X).apply ⟨point, covered point⟩,
    fun point sub => (rule.boundary.map X).natural ⟨point, covered point⟩ sub⟩
  over := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => (map.map X).apply ⟨point, covered point⟩) rule.describes
  onBoundary := Map.equal_of_apply_eq fun _ => rfl

private theorem agrees_on_guard {X Y : Model rule} (f : P.models.Hom X.old Y.old)
    {d : Nat} (point : (rule.guard.space X.old).At d) :
    (entry.change f).value.apply (X.value.apply point.val) =
      Y.value.apply ((rule.input.change f).apply point.val) := by
  let moved := (rule.guard.change f).apply point
  have reads := congrArg (fun map => map.apply point) (rule.includeGuard.natural f)
  exact (congrArg (entry.change f).value.apply (congrArg (fun map => map.apply point) X.onBoundary)).trans
    ((congrArg (fun map => map.apply point) (rule.boundary.natural f)).trans
      ((congrArg (fun map => map.apply moved) Y.onBoundary).symm.trans (congrArg Y.value.apply reads)))

def arrowFromCovered {X Y : Model rule} (f : P.models.Hom X.old Y.old) (covered : CoveredAt rule X.old) : Arrow X Y :=
  ⟨f, Map.equal_of_apply_eq fun point => agrees_on_guard rule f ⟨point, covered point⟩⟩

def arrowIntoThin {X Y : Model rule} (f : P.models.Hom X.old Y.old) (thin : ThinAt rule Y.old) : Arrow X Y where
  old := f
  preserves := by
    apply Map.equal_of_apply_eq
    intro d point
    let moved := (rule.input.change f).apply point
    by_cases active : rule.face.Holds ((rule.parameter.map Y.old).apply moved)
    · have same := congrArg (fun map => map.apply point) (rule.parameter.natural f)
      have atSource : rule.face.Holds ((rule.parameter.map X.old).apply point) := same.symm ▸ active
      exact agrees_on_guard rule f ⟨point, atSource⟩
    · exact thin moved active
        (((entry.change f).over _).trans
          ((congrArg (D.change f).apply (congrArg (fun map => map.apply point) X.over)).trans
            (congrArg (fun map => map.apply point) (rule.result.natural f))))
        (congrArg (fun map => map.apply moved) Y.over)

/-- A lift of the target field, universal for field maps over the chosen
    earlier arrow. The target and the written guard remain literal. -/
structure RightLift (target : Model rule) {A : P.models.Obj} (f : P.models.Hom A target.old) where
  value : Map (rule.input.space A) (entry.family A).family.total
  over : value.thenMap (entry.family A).family.projection = rule.result.map A
  boundary : (rule.includeGuard.map A).thenMap value = rule.boundary.map A
  reads : value.thenMap (entry.change f).value = (rule.input.change f).thenMap target.value
  factors : ∀ {source : Model rule} (g : P.models.Hom source.old A) (h : Arrow source target),
    P.models.thenDo g f = h.old →
    source.value.thenMap (entry.change g).value = (rule.input.change g).thenMap value

namespace RightLift

variable {A : P.models.Obj} {target : Model rule} {f : P.models.Hom A target.old}

def model (lift : RightLift rule target f) : Model rule := ⟨A, lift.value, lift.over, lift.boundary⟩

/-- Coverage at the apex suffices even when the output family has
    non-singleton fibres and its comparison is not Cartesian. -/
def ofCovered (covered : CoveredAt rule A) : RightLift rule target f where
  value := (boundaryModel rule A covered).value
  over := (boundaryModel rule A covered).over
  boundary := (boundaryModel rule A covered).onBoundary
  reads := (arrowFromCovered rule (X := boundaryModel rule A covered) (Y := target) f covered).preserves
  factors g _ _ := (arrowFromCovered rule (Y := boundaryModel rule A covered) g (covered_before rule g covered)).preserves

section Cartesian

variable (lift : (entry.change f).Lift)

private theorem fits {d : Nat} (point : (rule.input.space A).At d) :
    (entry.family target.old).family.projection.apply (target.value.apply ((rule.input.change f).apply point)) =
      (D.change f).apply ((rule.result.map A).apply point) :=
  (congrArg (fun map => map.apply ((rule.input.change f).apply point)) target.over).trans
    (congrArg (fun map => map.apply point) (rule.result.natural f)).symm

private def pulled : Map (rule.input.space A) (entry.family A).family.total where
  apply point := lift.lift ((rule.result.map A).apply point) (target.value.apply ((rule.input.change f).apply point))
    (fits rule point)
  natural point sub := by
    apply lift.ext
    · exact ((entry.family A).family.projection.natural _ sub).symm.trans
        ((congrArg (fun value => (D.space A).restrict value sub) (lift.lift_parameter _ _ _)).trans
          (((rule.result.map A).natural point sub).trans (lift.lift_parameter _ _ _).symm))
    · exact ((entry.change f).value.natural _ sub).symm.trans
        ((congrArg (fun value => (entry.family target.old).family.total.restrict value sub) (lift.lift_value _ _ _)).trans
          ((target.value.natural _ sub).trans
            ((congrArg target.value.apply ((rule.input.change f).natural point sub)).trans (lift.lift_value _ _ _).symm)))

private theorem pulled_over : (pulled rule lift).thenMap (entry.family A).family.projection = rule.result.map A :=
  Map.equal_of_apply_eq fun _ => lift.lift_parameter _ _ _

private theorem pulled_reads : (pulled rule lift).thenMap (entry.change f).value = (rule.input.change f).thenMap target.value :=
  Map.equal_of_apply_eq fun _ => lift.lift_value _ _ _

/-- The Cartesian comparison pulls back the exact target field and
    its original boundary, with no thinness needed at the target. -/
def ofCartesian : RightLift rule target f where
  value := pulled rule lift
  over := pulled_over rule lift
  reads := pulled_reads rule lift
  boundary := by
    apply Map.equal_of_apply_eq
    intro d point
    apply lift.ext
    · exact (congrArg (fun map => map.apply point.val) (pulled_over rule lift)).trans
        (congrArg (fun map => (map.map A).apply point) rule.describes).symm
    · exact (congrArg (fun map => map.apply point.val) (pulled_reads rule lift)).trans
        ((congrArg (fun map => target.value.apply (map.apply point)) (rule.includeGuard.natural f)).trans
          ((congrArg (fun map => map.apply ((rule.guard.change f).apply point)) target.onBoundary).trans
            (congrArg (fun map => map.apply point) (rule.boundary.natural f)).symm))
  factors {source} g h same := by
    apply Map.equal_of_apply_eq
    intro d point
    apply lift.ext
    · exact ((entry.change g).over (source.value.apply point)).trans
        ((congrArg (D.change g).apply (congrArg (fun map => map.apply point) source.over)).trans
          ((congrArg (fun map => map.apply point) (rule.result.natural g)).trans
            (congrArg (fun map => map.apply ((rule.input.change g).apply point)) (pulled_over rule lift)).symm))
    · exact (congrArg (fun map => map.apply (source.value.apply point)) (entry.map_comp g f)).symm.trans
        ((congrArg (fun arrow => (entry.change arrow).value.apply (source.value.apply point)) same).trans
          ((congrArg (fun map => map.apply point) h.preserves).trans
            ((congrArg (fun arrow => target.value.apply ((rule.input.change arrow).apply point)) same.symm).trans
              ((congrArg (fun map => target.value.apply (map.apply point)) (rule.input.change_comp g f)).trans
                (congrArg (fun map => map.apply ((rule.input.change g).apply point)) (pulled_reads rule lift)).symm))))

end Cartesian
end RightLift

private abbrev marks {X Y : Model rule} (f : Arrow X Y) := P.Marked f.old

section Roofs

variable (source target : Model rule)

abbrev OldRoof := Cocycle (D := P.models) P.Marked source.old target.old
abbrev FieldRoof := Cocycle (D := category rule) (marks rule) source target

/-- Only the right legs on original roofs out of the selected centre
    require a universal lift of the target field. -/
abbrev RoofLifts := ∀ roof : OldRoof rule source target, RightLift rule target roof.right

variable (right : RoofLifts rule source target) (thin : ThinAt rule source.old)

/-- Forgetting a guarded field keeps both legs and the original left mark. -/
def projectRoofs : Functor (Cocycle.category (D := category rule) (marks rule) source target)
    (Cocycle.category (D := P.models) P.Marked source.old target.old) :=
  SignatureGraphRoofPostcomparison.render (forget rule) (marks rule) P.Marked (fun _ marked => marked) source target

private def liftRoof (roof : OldRoof rule source target) : FieldRoof rule source target :=
  ⟨(right roof).model rule, arrowIntoThin rule roof.left thin, ⟨roof.right, (right roof).reads⟩, roof.cover⟩

private def liftRefinement {first next : OldRoof rule source target} (f : Cocycle.Refinement (D := P.models) P.Marked first next) :
    Cocycle.Refinement (D := category rule) (marks rule)
      (liftRoof rule source target right thin first) (liftRoof rule source target right thin next) where
  value := ⟨f.value, (right next).factors (source := (right first).model rule) f.value
    ⟨first.right, (right first).reads⟩ f.right⟩
  left := Arrow.ext f.left
  right := Arrow.ext f.right

/-- Lift all old roofs by reading the literal chosen target member. -/
def liftRoofs : Functor (Cocycle.category (D := P.models) P.Marked source.old target.old)
    (Cocycle.category (D := category rule) (marks rule) source target) where
  obj := liftRoof rule source target right thin
  map := liftRefinement rule source target right thin
  map_id _ := Cocycle.Refinement.ext (D := category rule) (marks rule) (Arrow.ext rfl)
  map_comp _ _ := Cocycle.Refinement.ext (D := category rule) (marks rule) (Arrow.ext rfl)

theorem lift_project : (liftRoofs rule source target right thin).comp (projectRoofs rule source target) =
    RoofNerves.Nerve.identity (Cocycle.category (D := P.models) P.Marked source.old target.old) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

private def intoLift (roof : FieldRoof rule source target) : Cocycle.Refinement (D := category rule) (marks rule) roof
    (liftRoof rule source target right thin ((projectRoofs rule source target).obj roof)) where
  value := ⟨P.models.id roof.apex.old,
    (right ((projectRoofs rule source target).obj roof)).factors _ roof.right (P.models.id_then _)⟩
  left := Arrow.ext (P.models.id_then _)
  right := Arrow.ext (P.models.id_then _)

/-- Each original roof refines its lift by an arrow over the identity
    of its own old apex. This compares the full nerves in all degrees. -/
def originalToLift : Transformation (RoofNerves.Nerve.identity (Cocycle.category (D := category rule) (marks rule) source target))
    ((projectRoofs rule source target).comp (liftRoofs rule source target right thin)) where
  component := intoLift rule source target right thin
  natural f := Cocycle.Refinement.ext (D := category rule) (marks rule)
    (Arrow.ext ((P.models.then_id f.value.old).trans (P.models.id_then _).symm))

def contraction (earlier : Contraction (Cocycle.category (D := P.models) P.Marked source.old target.old)) :
    Contraction (Cocycle.category (D := category rule) (marks rule) source target) :=
  earlier.retractAlong (projectRoofs rule source target) (liftRoofs rule source target right thin)
    (.reverse (.step (RoofNerves.Nerve.transformationHomotopy (originalToLift rule source target right thin))))

end Roofs

variable (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
  (supported : P.Supported D) (matching : EndpointSupport P entry)

private abbrev RoofModel (old : Prefix B) := SignatureNativeRawRoofInitiality.Model old

/-- Install on the actual endpoint prefix, keeping its marks, chosen
    Kan geometry, and original source value. -/
def install (prior : RoofModel P) (source : Model rule) (over : source.old = prior.object)
    (thin : ThinAt rule source.old) (lifts : ∀ target : Model rule, RoofLifts rule source target) :
    RoofModel (adjoin rule names terminal supported matching) where
  object := source
  outgoing target := contraction rule source target (lifts target) thin (over.symm ▸ prior.outgoing target.old)

/-- The original guard need cover only the reached earlier centre.
    Every marked left leg then pulls this coverage back to its apex. -/
def installCovered (prior : RoofModel P) (covered : CoveredAt rule prior.object) :
    RoofModel (adjoin rule names terminal supported matching) :=
  install rule names terminal supported matching prior (boundaryModel rule prior.object covered) rfl
    (fun point notCovered => (notCovered (covered point)).elim)
    (fun _ roof => RightLift.ofCovered rule (covered_before rule roof.left covered))

section RawHeads

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {code : RawTerm}

def representedCovered (head : Represented host site code) (prior : RoofModel P)
    (covered : CoveredAt head.boundary.rule prior.object) : RoofModel (Head.represented head).next :=
  installCovered head.boundary.rule head.declaration.naming head.declaration.fibres
    (P.generated_supported site.generated) head.declaration.support prior covered

def resolvedCovered (head : ResolvedEndpoint host site code) (prior : RoofModel P)
    (covered : CoveredAt head.rule prior.object) : RoofModel (Head.resolvedEndpoint head).next :=
  installCovered head.rule head.names head.fibres head.supported head.matching prior covered

def representedCartesian (head : Represented host site code) (prior : RoofModel P)
    (source : Model head.boundary.rule) (over : source.old = prior.object) (thin : ThinAt head.boundary.rule source.old)
    (lifts : ∀ target : Model head.boundary.rule, ∀ roof : OldRoof head.boundary.rule source target,
      (head.tree.evaluate.endpoint.change roof.right).Lift) : RoofModel (Head.represented head).next :=
  install head.boundary.rule head.declaration.naming head.declaration.fibres
    (P.generated_supported site.generated) head.declaration.support prior source over thin
    (fun target roof => RightLift.ofCartesian head.boundary.rule (lifts target roof))

def resolvedCartesian (head : ResolvedEndpoint host site code) (prior : RoofModel P)
    (source : Model head.rule) (over : source.old = prior.object) (thin : ThinAt head.rule source.old)
    (lifts : ∀ target : Model head.rule, ∀ roof : OldRoof head.rule source target,
      (head.display.change roof.right).Lift) : RoofModel (Head.resolvedEndpoint head).next :=
  install head.rule head.names head.fibres head.supported head.matching prior source over thin
    (fun target roof => RightLift.ofCartesian head.rule (lifts target roof))

end RawHeads

end
end NatCubical.Glue.Sections.SignatureNativeGuardedEndpointRoofLifting
