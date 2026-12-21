import CubicalSignatureNativePointedCubeCalculus
import CubicalSignatureNativeUniverseTraceMaps

namespace NatCubical.Glue.Sections.SignatureNativePointedTraceMaps

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeGraph universeName)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsDecodedFields (Field)
open SignatureNativeAlgebraFieldMaps (CodeEntry samplePoint)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureMixedDependentChoices (OverMap join split split_join)
open SignatureNativePointedRoofs (Model)
open SignatureNativePointedCubeCalculus (Cube pointImage pointConstant)
open SignatureAlgebraMapCubes (At forget time)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}}

abbrev scope (B : Context.{u}) := Scope.empty B

abbrev afterUniverse (B : Context.{u}) := (scope B).bind .universeType

abbrev code (B : Context.{u}) : Term (afterUniverse B).total russellUniverse.{u} := (CodeEntry.fresh (scope B)).code

abbrev pointType (B : Context.{u}) := TypeForm.decoded (code B)

def written : List RawType := [.typeUniverse, .decode (.variable 0)]

theorem pointRead (host : Host.{u}) (B : Context.{u}) :
    RawTerm.code host (afterUniverse B) (.variable 0) = some (code B) := (CodeEntry.fresh (scope B)).read host

abbrev endFields (host : Host.{u}) (B : Context.{u}) : Fields host ((afterUniverse B).bind (pointType B)) [] := .empty _

abbrev tailFields (host : Host.{u}) (B : Context.{u}) : Fields host (afterUniverse B) [.decode (.variable 0)] :=
  .extend (pointType B) (.decode (pointRead host B)) (endFields host B)

def fields (host : Host.{u}) (B : Context.{u}) : Fields host (scope B) written :=
  .extend .universeType (.typeUniverse _) (tailFields host B)

/-- The two model values are actual sections of the two successive checked formations. -/
structure Realization (B : Context.{u}) where
  codeGraph : Graph (TypeForm.universeType (Γ := (scope B).total)) (Map.identityMap B)
  point : Field (code B) codeGraph.lift

namespace Realization

variable (value : Realization B)

def tailChart (host : Host.{u}) : OverMap (basePrefix (tailFields host B)) value.codeGraph.lift :=
  join (formed := pointType B) (basePrefix (endFields host B)) value.point ⟨value.point.lift, rfl⟩

def chart (host : Host.{u}) : OverMap (basePrefix (fields host B)) (Map.identityMap B) :=
  join (formed := TypeForm.universeType (Γ := (scope B).total)) (basePrefix (tailFields host B)) value.codeGraph (value.tailChart host)

theorem chart_split (host : Host.{u}) :
    split (formed := TypeForm.universeType (Γ := (scope B).total)) (basePrefix (tailFields host B)) (value.chart host) =
      ⟨value.codeGraph, value.tailChart host⟩ :=
  split_join (basePrefix (tailFields host B)) value.codeGraph (value.tailChart host)

theorem tailChart_split (host : Host.{u}) :
    split (formed := pointType B) (basePrefix (endFields host B)) (value.tailChart host) =
      ⟨value.point, ⟨value.point.lift, rfl⟩⟩ :=
  split_join (basePrefix (endFields host B)) value.point ⟨value.point.lift, rfl⟩

abbrev namedCode : Map B russellUniverse.{u} := value.codeGraph.lift.thenMap (code B).name

theorem namedCode_eq : value.namedCode = universeName value.codeGraph := CodeEntry.fresh_name value.codeGraph

/-- Decode the selected point by pulling back the second field along its actual first graph. -/
def model : Model B where
  family := Russell.decodeFibrant value.namedCode
  point := value.point.member.term.name
  sectionAt := value.point.member.atParameter

theorem sampledPoint : (samplePoint value.point).value = value.model.point := by
  apply Map.equal_of_apply_eq
  intro d probe
  apply (SignatureLexical.decodedLift value.codeGraph.lift (code B).name).ext
  · exact ((samplePoint value.point).atParameter probe).trans (value.model.sectionAt probe).symm
  · exact congrArg (fun map => map.apply probe)
      ((Field.pullBase_reads value.codeGraph.lift (Map.identityMap B) value.point).trans value.point.member_reads.symm)

end Realization

private def memberAtRead {family : Fibrant.{u+1,u} B} (point : Map B family.family.total)
    (over : ∀ {d} (value : B.At d), family.family.projection.apply (point.apply value) = value)
    {written : Map B russellUniverse.{u}} (same : Russell.decodeFibrant written = family) : MemberAt written := by
  cases same
  exact ⟨.named point, over⟩

private theorem memberAtRead_value {family : Fibrant.{u+1,u} B} (point : Map B family.family.total)
    (over : ∀ {d} (value : B.At d), family.family.projection.apply (point.apply value) = value)
    {written : Map B russellUniverse.{u}} (same : Russell.decodeFibrant written = family) :
    HEq (memberAtRead point over same).term.name point := by
  cases same
  rfl

private def modelUniverse (chosen : Model B) : Graph TypeForm.universeType (Map.identityMap B) :=
  universeGraph (Map.identityMap B) chosen.family.classify

private theorem modelUniverse_decode (chosen : Model B) :
    Russell.decodeFibrant ((modelUniverse chosen).lift.thenMap (code B).name) = chosen.family := by
  have name : (modelUniverse chosen).lift.thenMap (code B).name = chosen.family.classify :=
    CodeEntry.fresh_name (scope := scope B) (modelUniverse chosen)
  exact (congrArg Russell.decodeFibrant name).trans (Russell.decodeFibrant_classify chosen.family)

/-- Every fixed-base pointed family gives a literal model of the actual checked two fields. -/
def realize (chosen : Model B) : Realization B where
  codeGraph := modelUniverse chosen
  point := Field.ofMember (memberAtRead chosen.point chosen.sectionAt (modelUniverse_decode chosen))

private theorem model_ext {first next : Model B} (family : first.family = next.family)
    (point : HEq first.point next.point) : first = next := by
  cases first
  cases next
  cases family
  cases point
  rfl

theorem model_realize (chosen : Model B) : (realize chosen).model = chosen := by
  apply model_ext (modelUniverse_decode chosen)
  exact (heq_of_eq (Field.member_ofMember_name (code := code B)
    (memberAtRead chosen.point chosen.sectionAt (modelUniverse_decode chosen)))).trans
    (memberAtRead_value chosen.point chosen.sectionAt (modelUniverse_decode chosen))

section Trace

open SignatureNativeFieldCubes (Step readMap readMap_restrict)

variable {sourceHost targetHost : Host.{u}} {source target : Realization B} {rank : Nat}

def emptyAt (B : Context.{u}) (rank : Nat) :
    Environment (first := scope B) (next := scope B) (Map.identityMap B) (Map.identityMap B) (Map.identityMap B) rank :=
  fun _ => none

abbrev Head (sourceHost targetHost : Host.{u}) (source target : Realization B) (rank : Nat) :=
  Step (first := scope B) (next := scope B) (sourceHost := sourceHost) (targetHost := targetHost)
    (emptyAt B rank) .typeUniverse source.codeGraph target.codeGraph

variable (head : Head sourceHost targetHost source target rank)

def headCube : At (source := ⟨B, universeName source.codeGraph⟩)
    (target := ⟨B, universeName target.codeGraph⟩) (Map.identityMap B) rank := by
  cases head with
  | «universe» value => exact value

def pointAnchor : Anchor (first := afterUniverse B) (next := afterUniverse B) source.codeGraph.lift target.codeGraph.lift
    (Map.identityMap B) rank 0 := Anchor.fresh source.codeGraph target.codeGraph (headCube head)

theorem pointAnchor_selected : head.nextEnvironment 0 = some (pointAnchor head) := by
  cases head
  rfl

/-- Read the point's comparison at its actual lexical universe reference in the accepted prefix. -/
def pointCube : SignatureNativePointedCubeCalculus.NativeCube source.model target.model rank :=
  readMap (pointAnchor head) (pointRead sourceHost B) (pointRead targetHost B)

private def retag {a a' b b' : Map B russellUniverse.{u}} (left : a = a') (right : b = b')
    (cube : At (source := ⟨B,a⟩) (target := ⟨B,b⟩) (Map.identityMap B) rank) :
    At (source := ⟨B,a'⟩) (target := ⟨B,b'⟩) (Map.identityMap B) rank := left ▸ right ▸ cube

private theorem retag_cancel {a a' b b' : Map B russellUniverse.{u}} (left : a = a') (right : b = b')
    (cube : At (source := ⟨B,a⟩) (target := ⟨B,b⟩) (Map.identityMap B) rank) :
    retag left.symm right.symm (retag left right cube) = cube := by
  cases left
  cases right
  rfl

theorem pointCube_eq : pointCube head = retag source.namedCode_eq.symm target.namedCode_eq.symm (headCube head) := rfl

def writeHead (cube : SignatureNativePointedCubeCalculus.NativeCube source.model target.model rank) :
    Head sourceHost targetHost source target rank :=
  .universe (retag source.namedCode_eq target.namedCode_eq cube)

theorem pointCube_writeHead (cube : SignatureNativePointedCubeCalculus.NativeCube source.model target.model rank) :
    pointCube (writeHead (sourceHost := sourceHost) (targetHost := targetHost) cube) = cube :=
  retag_cancel source.namedCode_eq target.namedCode_eq cube

theorem writeHead_pointCube : writeHead (pointCube head) = head := by
  cases head with
  | «universe» value =>
    exact congrArg Step.universe (retag_cancel source.namedCode_eq.symm target.namedCode_eq.symm value)

theorem pointCube_restrict {degree : Nat} (sub : CubeSub rank degree) :
    pointCube (head.restrict sub) = (pointCube head).restrict sub := by
  cases head with
  | «universe» value =>
    exact (readMap_restrict (Anchor.fresh source.codeGraph target.codeGraph value) (pointRead sourceHost B) (pointRead targetHost B) sub).symm

theorem strictPoint_iff :
    SignatureDecodedFieldCubes.PointPreserves
      (readMap (pointAnchor head) (pointRead sourceHost B) (pointRead targetHost B)) (Map.identityMap B)
      (samplePoint source.point) (samplePoint target.point) ↔
    pointImage (pointCube head) = pointConstant target.model rank := by
  have compares {d : Nat} (probe : (SignatureAlgebraMapCubes.Parameters B rank).At d) :
      (pointCube head).value.apply ((samplePoint source.point).value.apply probe.1, probe.2) =
        (pointImage (pointCube head)).apply probe :=
    congrArg (fun chosen => (pointCube head).value.apply (chosen, probe.2))
      (congrArg (fun name => name.apply probe.1) source.sampledPoint)
  constructor
  · intro law
    apply Map.equal_of_apply_eq
    intro d probe
    exact (compares probe).symm.trans ((law probe).trans (congrArg (fun name => name.apply probe.1) target.sampledPoint))
  · intro law d probe
    exact (compares probe).trans ((congrArg (fun name => name.apply probe) law).trans
      (congrArg (fun name => name.apply probe.1) target.sampledPoint).symm)

/-- With literally matching endpoint names, the original native point step is recovered. -/
def strictPoint (agrees : pointImage (pointCube head) = pointConstant target.model rank) :
    Step (sourceHost := sourceHost) (targetHost := targetHost) head.nextEnvironment (.decode (.variable 0)) source.point target.point :=
  .point (pointAnchor head) (pointAnchor_selected head) (pointRead sourceHost B) (pointRead targetHost B)
    ((strictPoint_iff head).mpr agrees)

/-- Keep the original universe step and compare the two actual decoded point graphs by a
    whole relative path at their selected lexical universe. The original strict point rule
    is recovered if its endpoint names agree strictly. -/
structure CoherentTrace (sourceHost targetHost : Host.{u}) (source target : Realization B) (rank : Nat) where
  first : Head sourceHost targetHost source target rank
  pointPath : RelativeMapHomotopy (forget B rank) target.model.family.family.projection
  atFalse : (pointPath.atEnd false).value = pointImage (pointCube first)
  atTrue : (pointPath.atEnd true).value = pointConstant target.model rank

namespace CoherentTrace

variable (trace : CoherentTrace sourceHost targetHost source target rank)

def read : Cube source.model target.model rank := ⟨pointCube trace.first, trace.pointPath, trace.atFalse, trace.atTrue⟩

def write (cube : Cube source.model target.model rank) : CoherentTrace sourceHost targetHost source target rank where
  first := writeHead cube.value
  pointPath := cube.pointPath
  atFalse := cube.atFalse.trans (congrArg pointImage (pointCube_writeHead cube.value).symm)
  atTrue := cube.atTrue

theorem read_write (cube : Cube source.model target.model rank) :
    (write (sourceHost := sourceHost) (targetHost := targetHost) cube).read = cube :=
  Cube.ext (pointCube_writeHead (sourceHost := sourceHost) (targetHost := targetHost) cube.value) rfl

private theorem ext {before after : CoherentTrace sourceHost targetHost source target rank} (head : before.first = after.first)
    (whole : before.pointPath = after.pointPath) : before = after := by
  cases before
  cases after
  cases head
  cases whole
  rfl

theorem write_read : write trace.read = trace := ext (writeHead_pointCube trace.first) rfl

def restrict {degree : Nat} (sub : CubeSub rank degree) : CoherentTrace sourceHost targetHost source target degree where
  first := trace.first.restrict sub
  pointPath := trace.pointPath.precompose (time B sub)
  atFalse := (congrArg (time B sub).thenMap trace.atFalse).trans
    (congrArg pointImage (pointCube_restrict trace.first sub).symm)
  atTrue := congrArg (time B sub).thenMap trace.atTrue

theorem read_restrict {degree : Nat} (sub : CubeSub rank degree) : (trace.restrict sub).read = trace.read.restrict sub :=
  Cube.ext (pointCube_restrict trace.first sub) rfl

theorem write_restrict (cube : Cube source.model target.model rank) {degree : Nat} (sub : CubeSub rank degree) :
    (write (sourceHost := sourceHost) (targetHost := targetHost) cube).restrict sub = write (cube.restrict sub) := by
  let limited := (write (sourceHost := sourceHost) (targetHost := targetHost) cube).restrict sub
  exact (write_read limited).symm.trans (congrArg write ((read_restrict (write cube) sub).trans
    (congrArg (fun value => Cube.restrict value sub) (read_write cube))))

private theorem read_injective : Function.Injective (read (sourceHost := sourceHost) (targetHost := targetHost)
    (source := source) (target := target) (rank := rank)) :=
  fun {first next} same => (write_read first).symm.trans ((congrArg write same).trans (write_read next))

def presheaf (sourceHost targetHost : Host.{u}) (source target : Realization B) : Presheaf.{u+2} where
  At := CoherentTrace sourceHost targetHost source target
  restrict value sub := value.restrict sub
  identity value := read_injective ((value.read_restrict CubeSub.identity).trans value.read.restrict_id)
  compose value one two := read_injective (((value.restrict one).read_restrict two).trans
    ((congrArg (fun read => Cube.restrict read two) (value.read_restrict one)).trans
      ((value.read.restrict_compose one two).trans (value.read_restrict (one.thenDo two)).symm)))
  congruent := by
    intro d e value one two same
    exact read_injective ((value.read_restrict one).trans ((value.read.restrict_congruent same).trans (value.read_restrict two).symm))

def iso (sourceHost targetHost : Host.{u}) (source target : Realization B) :
    Iso (presheaf sourceHost targetHost source target) (Cube.presheaf source.model target.model) where
  forward := ⟨read, fun value sub => (value.read_restrict sub).symm⟩
  backward := ⟨write, fun value sub => write_restrict value sub⟩
  backward_forward := write_read
  forward_backward := read_write

def realizedIso (sourceHost targetHost : Host.{u}) (source target : Model B) :
    Iso (presheaf sourceHost targetHost (realize source) (realize target)) (Cube.presheaf source target) :=
  let namedSpaces := (congrArg (fun model => Cube.presheaf model (realize target).model) (model_realize source)).trans
    (congrArg (Cube.presheaf source) (model_realize target))
  cast (congrArg (Iso (presheaf sourceHost targetHost (realize source) (realize target))) namedSpaces)
    (iso sourceHost targetHost (realize source) (realize target))

end CoherentTrace
end Trace

end
end NatCubical.Glue.Sections.SignatureNativePointedTraceMaps
