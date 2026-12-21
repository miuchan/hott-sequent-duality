import CubicalSignatureMemberChartDescent
import CubicalSignatureNativePrefixSignedCornerCharts

namespace NatCubical.Glue.Sections.SignatureNativeLexicalCechDescent

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt)
open SignatureLexicalChartReindex (MemberChart observeMember eraseCore_weaken_member member_name_of_observe)
open SignatureMemberChartDescent
  (ConstantOnFibers DegreewiseSurjective descendMap descendMap_reads descendMap_at precompose_injective observe_projection)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap scope_variable)

universe u v

noncomputable section

/-- A lexical read retains the written source, the actual checked value,
    and the complete selected member at the displayed result code. -/
structure Checked (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm)
    (code : Map scope.total russellUniverse.{u}) where
  value : Value scope.total
  checked : RawTerm.elaborate host scope source = some value
  member : MemberAt code
  erased : value.eraseCore = some (.member code member)

section Variables

variable {host : Host.{u}} {scope : Scope.{u}} {type : Map scope.total russellUniverse.{u}} {slot : Nat}
  (before : Checked host scope (.variable slot) type) (face : CofibrantParameterFace Cofibrations.original scope.base)

/-- The retained lexical slot actually rechecks in the restricted
    scope. The original complete member is transported by that chart. -/
def restrictVariable :
    {after : Checked host (restrictScope scope face) (.variable slot) ((lexicalMap scope face).thenMap type) //
      MemberChart (lexicalMap scope face) before.member after.member} := by
  let found := eraseCore_weaken_member (lexicalMap scope face) before.erased
  let outputCode := Classical.choose found
  let output := Classical.choose (Classical.choose_spec found)
  have info := Classical.choose_spec (Classical.choose_spec found)
  have read : RawTerm.elaborate host (restrictScope scope face) (.variable slot) =
      some (before.value.weaken (lexicalMap scope face)) :=
    (scope_variable scope face host slot).trans (by rw [before.checked]; rfl)
  have carried : ∀ (name : Map (restrictScope scope face).total russellUniverse.{u}) (member : MemberAt name),
      ((before.value.weaken (lexicalMap scope face)).eraseCore = some (.member name member)) →
      MemberChart (lexicalMap scope face) before.member member →
      {after : Checked host (restrictScope scope face) (.variable slot) ((lexicalMap scope face).thenMap type) //
        MemberChart (lexicalMap scope face) before.member after.member} := by
    intro name member erased chart
    cases chart.code_exact
    exact ⟨⟨before.value.weaken (lexicalMap scope face), read, member, erased⟩, chart⟩
  exact carried outputCode output info.1 info.2

theorem restrictVariable_value : (restrictVariable before face).val.value = before.value.weaken (lexicalMap scope face) :=
  Option.some.inj ((restrictVariable before face).val.checked.symm.trans
    ((scope_variable scope face host slot).trans (by rw [before.checked]; rfl)))

end Variables

variable {host : Host.{u}} {S : Context.{u}} (code : Map S russellUniverse.{u})

/-- A level-zero lexical chart interprets an original selected expression
    at the literal pullback of the common declared code. -/
structure Patch where
  scope : Scope.{u}
  change : Map scope.total S
  written : RawTerm
  read : Checked host scope written (change.thenMap code)

variable {code}

/-- A single mixed-corner replay names one actual checked expression and
    observes the original two selected lexical members along both projections. -/
structure Replay (first next : Patch (host := host) code) where
  scope : Scope.{u}
  left : Map scope.total first.scope.total
  right : Map scope.total next.scope.total
  square : left.thenMap first.change = right.thenMap next.change
  written : RawTerm
  code : Map scope.total russellUniverse.{u}
  read : Checked host scope written code
  leftChart : MemberChart left first.read.member read.member
  rightChart : MemberChart right next.read.member read.member

namespace Replay

variable {first next : Patch (host := host) code} (replay : Replay first next)

/-- This is the literal corner of the two lexical context changes,
    even when the level-zero charts have repeated lifts. -/
def corner : Map replay.scope.total (next.change.pullback first.change) where
  apply point := ⟨(replay.left.apply point, replay.right.apply point),
    (congrArg (fun map => map.apply point) replay.square).symm⟩
  natural point sub := Subtype.ext (Prod.ext (replay.left.natural point sub) (replay.right.natural point sub))

theorem observes {d : Nat} (point : replay.scope.total.At d) :
    (observeMember first.read.member).apply (replay.left.apply point) =
      (observeMember next.read.member).apply (replay.right.apply point) :=
  (congrArg (fun map => map.apply point) replay.leftChart.observed).symm.trans
    (congrArg (fun map => map.apply point) replay.rightChart.observed)

end Replay

/-- A family of lexical rechecks jointly covers the entire actual
    fibre-product corner, in every probe degree. -/
structure CornerCover (first next : Patch (host := host) code) where
  index : Type u
  replay : index → Replay first next
  covers : ∀ {d : Nat} (point : (next.change.pullback first.change).At d),
    ∃ i, ∃ lift : (replay i).scope.total.At d, (replay i).corner.apply lift = point

variable {I : Type v} (patch : I → Patch (host := host) code)

/-- The first two stages of a lexical Čech cover. Each actual pair of
    lifts, including two lifts in a single chart, has a checked corner. -/
structure Atlas where
  covers : ∀ {d : Nat} (point : S.At d), ∃ i, ∃ lift : (patch i).scope.total.At d, (patch i).change.apply lift = point
  overlaps : ∀ i j, CornerCover (patch i) (patch j)

namespace Atlas

variable (atlas : Atlas patch)

private def names : Presheaf.{max (u+1) v} where
  At d := Σ i, (patch i).scope.total.At d
  restrict point sub := ⟨point.1, (patch point.1).scope.total.restrict point.2 sub⟩
  identity point := Sigma.ext rfl (heq_of_eq ((patch point.1).scope.total.identity point.2))
  compose point before after := Sigma.ext rfl (heq_of_eq ((patch point.1).scope.total.compose point.2 before after))
  congruent point _ _ same := Sigma.ext rfl (heq_of_eq ((patch point.1).scope.total.congruent point.2 same))

private def toBase : Map (names patch) S where
  apply point := (patch point.1).change.apply point.2
  natural point sub := (patch point.1).change.natural point.2 sub

private def observations : Map (names patch) Russell.decoded.total where
  apply point := (observeMember (patch point.1).read.member).apply point.2
  natural point sub := (observeMember (patch point.1).read.member).natural point.2 sub

include atlas

private theorem onto : DegreewiseSurjective (toBase patch) := by
  intro d point
  obtain ⟨i, named, reached⟩ := atlas.covers point
  exact ⟨⟨i, named⟩, reached⟩

/-- Reports on every mixed corner resolve to the same whole observed
    member, retaining the typed local reads on both sides. -/
theorem corner_observation {i j : I} {d : Nat} {left : (patch i).scope.total.At d} {right : (patch j).scope.total.At d}
    (paired : (patch i).change.apply left = (patch j).change.apply right) :
    (observeMember (patch i).read.member).apply left = (observeMember (patch j).read.member).apply right := by
  let overlap := atlas.overlaps i j
  let point : ((patch j).change.pullback (patch i).change).At d := ⟨(left, right), paired.symm⟩
  obtain ⟨k, lift, same⟩ := overlap.covers point
  let checked := overlap.replay k
  have readsLeft := congrArg (fun named => named.val.1) same
  have readsRight := congrArg (fun named => named.val.2) same
  exact (congrArg (observeMember (patch i).read.member).apply readsLeft.symm).trans
    ((checked.observes lift).trans (congrArg (observeMember (patch j).read.member).apply readsRight))

private theorem equalOnFibres : ConstantOnFibers (toBase patch) (observations patch) :=
  fun {_ _ _} same => corner_observation patch atlas same

/-- The complete universal observation descends by comparing the
    restricted choice with the independently selected restricted probe. -/
def observed : Map S Russell.decoded.total :=
  descendMap (toBase patch) (onto patch atlas) (observations patch) (equalOnFibres patch atlas)

theorem observed_reads (i : I) : (patch i).change.thenMap (observed patch atlas) = observeMember (patch i).read.member :=
  Map.equal_of_apply_eq fun point => descendMap_at (toBase patch) (onto patch atlas)
    (observations patch) (equalOnFibres patch atlas) ⟨i, point⟩

private theorem observed_over : (observed patch atlas).thenMap Russell.decoded.projection = code := by
  apply precompose_injective (toBase patch) (onto patch atlas)
  apply Map.equal_of_apply_eq
  intro d point
  let p := patch point.1
  change Russell.decoded.projection.apply ((observed patch atlas).apply (p.change.apply point.2)) =
    (p.change.thenMap code).apply point.2
  have chosen := congrArg (fun (map : Map p.scope.total Russell.decoded.{u}.total) => map.apply point.2)
    (observed_reads patch atlas point.1)
  exact (congrArg Russell.decoded.projection.apply chosen).trans
    (congrArg (fun map => map.apply point.2) (observe_projection p.read.member))

/-- One actual typed member on the entire written union profile. Only
    the presheaf sample choices are noncomputable. -/
def member : MemberAt code :=
  let lift := Russell.decoded.reindexLift code
  let read := observed patch atlas
  let over : ∀ {d} (point : S.At d), Russell.decoded.projection.apply (read.apply point) = code.apply point :=
    fun point => congrArg (fun map => map.apply point) (observed_over patch atlas)
  ⟨Term.named (liftMap lift (Map.identityMap _) read over), fun point => lift.lift_parameter point (read.apply point) (over point)⟩

theorem member_observed : observeMember (member patch atlas) = observed patch atlas :=
  Map.equal_of_apply_eq fun point => (Russell.decoded.reindexLift code).lift_value point
    ((observed patch atlas).apply point) (congrArg (fun map => map.apply point) (observed_over patch atlas))

theorem member_reads (i : I) : MemberChart (patch i).change (member patch atlas) (patch i).read.member :=
  ⟨rfl, (observed_reads patch atlas i).symm.trans (congrArg (patch i).change.thenMap (member_observed patch atlas).symm)⟩

/-- The exact whole native member name is uniquely detected by the
    actual local charts, independently of how the cover was chosen. -/
theorem member_unique (other : MemberAt code)
    (agrees : ∀ i, MemberChart (patch i).change other (patch i).read.member) :
    other.term.name = (member patch atlas).term.name := by
  apply member_name_of_observe
  apply precompose_injective (toBase patch) (onto patch atlas)
  exact Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2)
    ((agrees point.1).observed.symm.trans (member_reads patch atlas point.1).observed)

end Atlas
end
end NatCubical.Glue.Sections.SignatureNativeLexicalCechDescent
