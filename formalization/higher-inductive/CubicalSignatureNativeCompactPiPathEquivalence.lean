import CubicalSignatureNativeCompactPiPathAssembly

namespace NatCubical.Glue.Sections.SignatureNativeCompactPiPathEquivalence

open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap name_readLine)
open SignatureNativeCodeLineGeometry (cylinderMap read_nameLine)
open SignatureNativePiClockComparison (evaluate evaluate_post evaluate_pre evaluate_signed)
open SignatureNativeCompactPiPathAssembly (Arguments argument drop readPath readPath_end readPath_pre readPath_post readPath_constant
  evaluate_constant assemble assemble_projects abstract abstract_projects abstract_evaluation atArgument atArgument_projects)
open SignatureNativePrefixProductBinderSections (curryMap curry_beta weakenOpened)
open SmallDisplayedProducts (fibrant encodeMap decodeMap encodeMap_decodeMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths constant)
open CubicalMaps (Iso)

universe u

noncomputable section

private def namedLine {S E : Context.{u}} (whole : Map S (paths E)) : NamedLine S E :=
  ⟨whole.apply, whole.natural, fun side => whole.thenMap (endpoint E side), fun _ _ => rfl⟩

theorem readPath_evaluate {S E : Context.{u}} (whole : Map S (paths E)) :
    readPath (evaluate whole) = whole :=
  Map.equal_of_apply_eq fun point => congrArg (fun line => line.value point) (read_nameLine (namedLine whole))

theorem evaluate_readPath {S E : Context.{u}} (named : Map (Cylinder S) E) :
    evaluate (readPath named) = named :=
  name_readLine named

variable {S D : Context.{u}} {V : Fibrant.{u+1,u} D} {Y : Fibrant.{u+1,u} V.family.total}
  (base : Map S D)

abbrev clockBase := (drop S).thenMap base

/-- Reorder the actual argument and clock coordinates, retaining the
    original pullback equation without any change of argument. -/
def clockChart : Iso (Cylinder (Arguments (V := V) base)) (Arguments (V := V) (clockBase base)) where
  forward := ⟨fun point => ⟨((point.1.val.1, point.2), point.1.val.2), point.1.property⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => (⟨(point.val.1.1, point.val.2), point.property⟩, point.val.1.2), fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- The compact abstraction evaluates back to the original body at
    every generalized argument of the actual dependent pullback. -/
theorem atArgument_abstract (body : Map (Arguments (V := V) base) Y.family.total)
    (over : body.thenMap Y.family.projection = argument (V := V) base) :
    atArgument base (abstract base body over) (abstract_projects base body over) = body := by
  apply Map.equal_of_apply_eq
  intro d point
  let site := V.family.projection.pullbackProjection base
  let fits : (argument (V := V) base).thenMap V.family.projection = site.thenMap base :=
    Map.equal_of_apply_eq fun request => request.property
  let curried := curryMap V.family.projection Y.family.projection base body over
  have encoded := encodeMap_decodeMap V.family Y.family (curried.apply point.val.1)
  have beta := curry_beta V.family.projection Y.family.projection base body over site (argument (V := V) base)
    fits point
  exact (DependentProduct.evaluate_eq encoded rfl point.property point.property).trans beta

section Extract

variable (whole : Map S (paths (fibrant V Y).family.total))
  (over : whole.thenMap (applyPaths (fibrant V Y).family.projection) = base.thenMap (constant D))

include over in
theorem timed_over : (evaluate whole).thenMap (fibrant V Y).family.projection = clockBase base :=
  (evaluate_post whole (fibrant V Y).family.projection).symm.trans
    ((congrArg evaluate over).trans (evaluate_constant base))

/-- Evaluate the whole compact path at the same argument throughout
    its clock, and read the resulting named body line. -/
def extract : Map (Arguments (V := V) base) (paths Y.family.total) :=
  readPath ((clockChart (V := V) base).forward.thenMap
    (atArgument (clockBase base) (evaluate whole) (timed_over base whole over)))

theorem extract_projects : (extract base whole over).thenMap (applyPaths Y.family.projection) =
    (argument (V := V) base).thenMap (constant V.family.total) := by
  rw [extract, ← readPath_post]
  change readPath ((clockChart (V := V) base).forward.thenMap
    ((atArgument (clockBase base) (evaluate whole) (timed_over base whole over)).thenMap Y.family.projection)) = _
  rw [atArgument_projects]
  exact readPath_constant (argument (V := V) base)

end Extract

private theorem atArgument_congr {first next : Map S (fibrant V Y).family.total}
    (same : first = next)
    (before : first.thenMap (fibrant V Y).family.projection = base)
    (after : next.thenMap (fibrant V Y).family.projection = base) :
    atArgument base first before = atArgument base next after := by
  cases same
  rfl

private theorem abstract_congr {first next : Map (Arguments (V := V) base) Y.family.total}
    (same : first = next)
    (before : first.thenMap Y.family.projection = argument (V := V) base)
    (after : next.thenMap Y.family.projection = argument (V := V) base) :
    abstract base first before = abstract base next after := by
  cases same
  rfl

section Assemble

variable (body : Map (Arguments (V := V) base) (paths Y.family.total))
  (over : body.thenMap (applyPaths Y.family.projection) =
    (argument (V := V) base).thenMap (constant V.family.total))

def clockBody : Map (Arguments (V := V) (clockBase base)) Y.family.total :=
  (clockChart (V := V) base).backward.thenMap (evaluate body)

include over in
theorem clockBody_projects : (clockBody base body).thenMap Y.family.projection =
    argument (V := V) (clockBase base) :=
  (congrArg (clockChart (V := V) base).backward.thenMap (evaluate_post body Y.family.projection).symm).trans
    ((congrArg (fun map => (clockChart (V := V) base).backward.thenMap (evaluate map)) over).trans
      (congrArg (clockChart (V := V) base).backward.thenMap (evaluate_constant (argument (V := V) base))))

theorem evaluate_assemble : evaluate (assemble base body over) =
    abstract (clockBase base) (clockBody base body) (clockBody_projects base body over) :=
  evaluate_readPath _

/-- Evaluating an abstracted compact path at the fixed argument recovers
    the original body path, as an equality of entire cubical maps. -/
theorem extract_assemble : extract base (assemble base body over) (assemble_projects base body over) = body := by
  unfold extract
  rw [atArgument_congr (clockBase base) (evaluate_assemble base body over)
      (timed_over base (assemble base body over) (assemble_projects base body over))
      (abstract_projects (clockBase base) (clockBody base body) (clockBody_projects base body over)),
    atArgument_abstract]
  exact readPath_evaluate body

end Assemble

section Inverse

variable (whole : Map S (paths (fibrant V Y).family.total))
  (over : whole.thenMap (applyPaths (fibrant V Y).family.projection) = base.thenMap (constant D))

/-- Abstracting the pointwise body path returns the entire original compact
    path, using the already verified dependent product eta equation. -/
theorem assemble_extract : assemble base (extract base whole over) (extract_projects base whole over) = whole := by
  have body : clockBody base (extract base whole over) = atArgument (clockBase base) (evaluate whole)
      (timed_over base whole over) := by
    unfold clockBody extract
    rw [evaluate_readPath]
    rfl
  have evaluated : evaluate (assemble base (extract base whole over) (extract_projects base whole over)) =
      evaluate whole :=
    (evaluate_assemble base (extract base whole over) (extract_projects base whole over)).trans
      ((abstract_congr (clockBase base) body _ _).trans
        (abstract_evaluation (clockBase base) (evaluate whole) (timed_over base whole over)))
  exact (readPath_evaluate _).symm.trans ((congrArg readPath evaluated).trans (readPath_evaluate whole))

end Inverse

theorem atArgument_pre {T : Context.{u}} (change : Map T S) (named : Map S (fibrant V Y).family.total)
    (over : named.thenMap (fibrant V Y).family.projection = base) :
    (weakenOpened V.family.projection base change).thenMap (atArgument base named over) =
      atArgument (change.thenMap base) (change.thenMap named) (congrArg change.thenMap over) :=
  Map.equal_of_apply_eq fun _ => rfl

section Natural

variable (whole : Map S (paths (fibrant V Y).family.total))
  (over : whole.thenMap (applyPaths (fibrant V Y).family.projection) = base.thenMap (constant D))

include over in
theorem endpoint_projects (side : Bool) :
    (whole.thenMap (endpoint (fibrant V Y).family.total side)).thenMap (fibrant V Y).family.projection = base :=
  (congrArg (fun named => named.thenMap (fibrant V Y).family.projection) (evaluate_signed whole side)).symm.trans
    (congrArg (endpointMap S side).thenMap (timed_over base whole over))

/-- Extraction on a signed endpoint evaluates the same endpoint at the
    unchanged dependent argument. -/
theorem extract_end (side : Bool) :
    (extract base whole over).thenMap (endpoint Y.family.total side) =
      atArgument base (whole.thenMap (endpoint (fibrant V Y).family.total side)) (endpoint_projects base whole over side) := by
  rw [extract, readPath_end]
  change (weakenOpened V.family.projection (clockBase base) (endpointMap S side)).thenMap
    (atArgument (clockBase base) (evaluate whole) (timed_over base whole over)) = _
  rw [atArgument_pre]
  exact atArgument_congr base (evaluate_signed whole side) _ _

/-- Extraction commutes with arbitrary exterior substitution of the fixed
    base and its pulled actual argument. -/
theorem extract_pre {T : Context.{u}} (change : Map T S) :
    extract (change.thenMap base) (change.thenMap whole) (congrArg change.thenMap over) =
      (weakenOpened V.family.projection base change).thenMap (extract base whole over) := by
  rw [extract, ← readPath_pre]
  apply congrArg readPath
  let lifted := cylinderMap change
  let earlier := timed_over (change.thenMap base) (change.thenMap whole) (congrArg change.thenMap over)
  have read := (atArgument_congr (clockBase (change.thenMap base)) (evaluate_pre change whole) earlier _).trans
    (atArgument_pre (clockBase base) lifted (evaluate whole) (timed_over base whole over)).symm
  exact congrArg (clockChart (V := V) (change.thenMap base)).forward.thenMap read

end Natural

private theorem assemble_congr {first next : Map (Arguments (V := V) base) (paths Y.family.total)}
    (same : first = next)
    (before : first.thenMap (applyPaths Y.family.projection) =
      (argument (V := V) base).thenMap (constant V.family.total))
    (after : next.thenMap (applyPaths Y.family.projection) =
      (argument (V := V) base).thenMap (constant V.family.total)) :
    assemble base first before = assemble base next after := by
  cases same
  rfl

/-- The inverse direction of the correspondence commutes with the same
    arbitrary exterior substitutions. -/
theorem assemble_pre {T : Context.{u}} (change : Map T S)
    (body : Map (Arguments (V := V) base) (paths Y.family.total))
    (over : body.thenMap (applyPaths Y.family.projection) =
      (argument (V := V) base).thenMap (constant V.family.total)) :
    change.thenMap (assemble base body over) =
      assemble (change.thenMap base) ((weakenOpened V.family.projection base change).thenMap body)
        (congrArg (weakenOpened V.family.projection base change).thenMap over) := by
  let newPath := change.thenMap (assemble base body over)
  let fits := congrArg change.thenMap (assemble_projects base body over)
  have read := (extract_pre base (assemble base body over) (assemble_projects base body over) change).trans
    (congrArg (weakenOpened V.family.projection base change).thenMap (extract_assemble base body over))
  exact (assemble_extract (change.thenMap base) newPath fits).symm.trans
    (assemble_congr (change.thenMap base) read _ _)

/-- Sections of the body path family that are vertical over the original
    dependent argument. -/
abbrev VerticalBody (Y : Fibrant.{u+1,u} V.family.total) :=
  { body : Map (Arguments (V := V) base) (paths Y.family.total) //
    body.thenMap (applyPaths Y.family.projection) = (argument (V := V) base).thenMap (constant V.family.total) }

/-- Compact product paths over the constant original base. -/
abbrev VerticalProduct (Y : Fibrant.{u+1,u} V.family.total) :=
  { whole : Map S (paths (fibrant V Y).family.total) //
    whole.thenMap (applyPaths (fibrant V Y).family.projection) = base.thenMap (constant D) }

def toProduct (body : VerticalBody base Y) : VerticalProduct base Y :=
  ⟨assemble base body.val body.property, assemble_projects base body.val body.property⟩

def toBody (product : VerticalProduct base Y) : VerticalBody base Y :=
  ⟨extract base product.val product.property, extract_projects base product.val product.property⟩

theorem toBody_toProduct (body : VerticalBody base Y) : toBody base (toProduct base body) = body :=
  Subtype.ext (extract_assemble base body.val body.property)

theorem toProduct_toBody (product : VerticalProduct base Y) : toProduct base (toBody base product) = product :=
  Subtype.ext (assemble_extract base product.val product.property)

end
end NatCubical.Glue.Sections.SignatureNativeCompactPiPathEquivalence
