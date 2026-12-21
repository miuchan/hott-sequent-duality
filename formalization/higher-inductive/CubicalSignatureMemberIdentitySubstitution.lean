import CubicalSignatureLexical
import CubicalStrictSmallPathKan

namespace NatCubical.Glue.Sections.SignatureIdentityCompiler.MemberIdentity

open SignatureSurface (MemberAt)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {Γ Δ : Context.{u}} (identity : MemberIdentity Γ) (change : Map Δ Γ)

private theorem endpoint_parameter (side : Bool) {d : Nat} (entry : Δ.At d) :
    ((change.thenMap (identity.line.endpoint side)).apply entry).1 = change.apply entry :=
  (identity.line.endpoint_at side (change.apply entry)).trans (restrict_weaken_close Γ (change.apply entry) side)

def endpointMember (side : Bool) : MemberAt (change.thenMap identity.type) :=
  SignatureLexical.member change identity.type (change.thenMap (identity.line.endpoint side))
    (endpoint_parameter identity change side)

/-- Substitute both original endpoints into the actual decoded type.
Its path code will have precisely the pulled back chosen operations. -/
def substitute : MemberIdentity Δ :=
  ⟨change.thenMap identity.type, (endpointMember identity change false).term.name,
    (endpointMember identity change true).term.name, (endpointMember identity change false).atParameter,
    (endpointMember identity change true).atParameter⟩

theorem substitute_ambient : identity.ambient.reindex change = (identity.substitute change).ambient :=
  (⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose _ _

def substitutionShape : PathLine.LinePull identity.line change change where
  line entry := Δ.restrict entry CubeSub.weaken
  natural := restrict_weaken_lift Δ
  over entry := (change.natural entry CubeSub.weaken).symm

theorem pathLine_ext {base A B : Context.{u}} {projection : Map A B} {left right : PathLine base projection}
    (line : ∀ {d : Nat} (entry : base.At d), left.line entry = right.line entry)
    (ends : ∀ side, left.endpoint side = right.endpoint side) : left = right := by
  cases left with
  | mk leftLine leftNatural leftEnds leftAt =>
    cases right with
    | mk rightLine rightNatural rightEnds rightAt =>
      have lineName : @leftLine = @rightLine := funext fun _ => funext fun entry => line entry
      have endName : leftEnds = rightEnds := funext ends
      cases lineName
      cases endName
      rfl

abbrev substitutedLine := StrictSmallDisplayedPaths.namedLine identity.ambient identity.line change change
  (substitutionShape identity change) (identity.substitute_ambient change)

theorem substituted_line : substitutedLine identity change = (identity.substitute change).line := by
  refine pathLine_ext (fun _ => rfl) ?_
  intro side
  apply Map.equal_of_apply_eq
  intro d entry
  let chosen := (identity.substitute change).line
  let old := identity.line
  let projection := SignatureLexical.decodedMap change identity.type
  let lift := SignatureLexical.decodedLift change identity.type
  apply lift.ext
  · exact ((substitutedLine identity change).endpoint_at side entry).trans (chosen.endpoint_at side entry).symm
  · have reads : projection.value.apply ((chosen.endpoint side).apply entry) =
        (old.endpoint side).apply (change.apply entry) := by
      cases side
      · exact SignatureLexical.member_reads change identity.type (change.thenMap (identity.line.endpoint false))
          (endpoint_parameter identity change false) entry
      · exact SignatureLexical.member_reads change identity.type (change.thenMap (identity.line.endpoint true))
          (endpoint_parameter identity change true) entry
    exact ((substitutionShape identity change).endpoint_maps projection lift side entry).trans reads.symm

theorem substitute_family : identity.family.reindex change = (identity.substitute change).family :=
  (StrictSmallDisplayedPaths.reindex_named_fibrant identity.ambient identity.line change change
    (substitutionShape identity change) (identity.substitute_ambient change)).trans
    (congrArg (SmallDisplayedPaths.fibrant (identity.substitute change).ambient) (substituted_line identity change))

/-- Actual native member identity codes commute with every contextual
substitution, including the chosen Kan operations in the name. -/
theorem substitute_code : (identity.substitute change).code = change.thenMap identity.code :=
  (congrArg Fibrant.classify (identity.substitute_family change)).symm.trans
    (StrictSmallDisplayedPaths.classify_change identity.family change)

private theorem decoded_universal (code : Map Γ russellUniverse.{u}) :
    (SignatureLexical.decodedMap change code).value.thenMap (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d value
  let universal : Fibrant.{u+1,u} russellUniverse.{u} := ⟨Russell.decoded, Russell.decodedKan⟩
  let agrees := congrArg Fibrant.family (universal.reindex_compose code change)
  let projection := SignatureLexical.decodedMap change code
  exact Sigma.ext (congrArg code.apply (projection.over value))
    ((Russell.decodeFibrant code).family.realizedMap_value change agrees value)

/-- At a substituted positive cut the two endpoint reads are the
original selected members in the universal decoded family. -/
theorem substitute_endpoint (side : Bool) :
    ((identity.substitute change).line.endpoint side).thenMap
        (Russell.decoded.reindexFamilyMap (identity.substitute change).type).value =
      (change.thenMap (identity.line.endpoint side)).thenMap (Russell.decoded.reindexFamilyMap identity.type).value := by
  let endpoint := endpointMember identity change side
  have exactRead : endpoint.term.name.thenMap (SignatureLexical.decodedMap change identity.type).value =
      change.thenMap (identity.line.endpoint side) :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads change identity.type
      (change.thenMap (identity.line.endpoint side)) (endpoint_parameter identity change side) entry
  have decoded := (congrArg endpoint.term.name.thenMap (decoded_universal change identity.type)).symm.trans
    (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap identity.type).value) exactRead)
  cases side <;> exact decoded

theorem eq_of_endpoints {first next : MemberIdentity Γ} (code : first.type = next.type)
    (low : first.first.thenMap (Russell.decoded.reindexFamilyMap first.type).value =
      next.first.thenMap (Russell.decoded.reindexFamilyMap next.type).value)
    (high : first.next.thenMap (Russell.decoded.reindexFamilyMap first.type).value =
      next.next.thenMap (Russell.decoded.reindexFamilyMap next.type).value) : first = next := by
  rcases first with ⟨a, x, y, xAt, yAt⟩
  rcases next with ⟨b, z, w, zAt, wAt⟩
  dsimp only at code low high
  subst b
  have xz : x = z := Map.equal_of_apply_eq fun entry =>
    (Russell.decoded.reindexLift a).ext ((xAt entry).trans (zAt entry).symm) (congrArg (fun name => name.apply entry) low)
  have yw : y = w := Map.equal_of_apply_eq fun entry =>
    (Russell.decoded.reindexLift a).ext ((yAt entry).trans (wAt entry).symm) (congrArg (fun name => name.apply entry) high)
  cases xz
  cases yw
  rfl

theorem substitute_reflexive_code (code : Map Γ russellUniverse.{u}) (value : MemberAt code) :
    let old := MemberIdentity.reflexive code value.term.name value.atParameter
    let pulled := SignatureLexical.member change code (change.thenMap value.term.name) (fun entry => value.atParameter (change.apply entry))
    (MemberIdentity.reflexive (change.thenMap code) pulled.term.name pulled.atParameter).code = change.thenMap old.code :=
  (MemberIdentity.reflexive code value.term.name value.atParameter).substitute_code change

end
end NatCubical.Glue.Sections.SignatureIdentityCompiler.MemberIdentity
