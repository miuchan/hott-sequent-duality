import CubicalSignatureDeclaredVariableReplay
import CubicalSignatureLexicalChartReindex
import CubicalSignatureLocatedSourceReindex

namespace NatCubical.Glue.Sections.SignatureBoundDecodedReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureLargeApplication (Over)
open SignatureLocatedSourceReindex (decodedSquare)
open SignatureDeclaredVariableReplay (BoundTransport)
open SignatureLexicalChartReindex (MemberChart observeMember observe_lift decodedMap_observe)

universe u v

noncomputable section

variable {Γ Δ X Y : Context.{u}}

/-- The decoded-domain comparison used by the native declaration
scope preserves the actual universal decoded coordinates. -/
theorem decodedSquare_observe (base : Map Y X) (first : Term X russellUniverse.{u})
    (next : Term Y russellUniverse.{u}) (names : next.name = base.thenMap first.name) :
    (decodedSquare first next names).value.thenMap (Russell.decoded.reindexFamilyMap first.name).value =
      (Russell.decoded.reindexFamilyMap next.name).value := by
  rcases next with ⟨nextName, expression⟩
  change nextName = base.thenMap first.name at names
  subst nextName
  exact decodedMap_observe base first.name

section Decoded

variable (change : Map Δ Γ) {base : Map Y X}
  (first : Term X russellUniverse.{u}) (next : Term Y russellUniverse.{u})
  (prior : Map Γ X) (later : Map Δ Y)
  (oldTerm : Term Γ (Russell.decodeFibrant first.name).family.total)
  (newTerm : Term Δ (Russell.decodeFibrant next.name).family.total)
  (oldAt : Over (Russell.decodeFibrant first.name).family.projection prior oldTerm)
  (newAt : Over (Russell.decodeFibrant next.name).family.projection later newTerm)

local notation "OldValue" => Value.bound (TypeAt.mk X (TypeForm.decoded first) prior) oldTerm oldAt
local notation "NextValue" => Value.bound (TypeAt.mk Y (TypeForm.decoded next) later) newTerm newAt

/-- A decoded variable replays both the bound transport and the two
actual erasure reads of that transport. -/
structure Reads (change : Map Δ Γ) (old : Value Γ) (next : Value Δ) : Prop where
  bound : BoundTransport change old next
  members :
    ∃ (firstCode : Map Γ russellUniverse.{u}) (oldMember : MemberAt firstCode)
      (nextCode : Map Δ russellUniverse.{u}) (nextMember : MemberAt nextCode),
      old.eraseCore = some (.member firstCode oldMember) ∧
        next.eraseCore = some (.member nextCode nextMember) ∧ MemberChart change oldMember nextMember

/-- An explicitly chosen Cartesian historical map is sufficient if
it preserves the coordinates seen by Russell decoding. The source
and target values can come from independently checked type formations. -/
theorem of_observing_square
    (square : FamilyMap (Russell.decodeFibrant next.name).family.projection
      (Russell.decodeFibrant first.name).family.projection base)
    (cartesian : Nonempty square.Lift) (names : next.name = base.thenMap first.name)
    (observe : square.value.thenMap (Russell.decoded.reindexFamilyMap first.name).value =
      (Russell.decoded.reindexFamilyMap next.name).value)
    (parameters : later.thenMap base = change.thenMap prior)
    (named : newTerm.name.thenMap square.value = change.thenMap oldTerm.name) :
    Reads change (OldValue) (NextValue) := by
  let oldMember := SignatureLexical.member prior first.name oldTerm.name oldAt
  let nextMember := SignatureLexical.member later next.name newTerm.name newAt
  refine ⟨.along square cartesian parameters named, ⟨_, oldMember, _, nextMember, rfl, rfl, ?_, ?_⟩⟩
  · calc
      later.thenMap next.name = later.thenMap (base.thenMap first.name) := congrArg later.thenMap names
      _ = (later.thenMap base).thenMap first.name := Map.equal_of_apply_eq fun _ => rfl
      _ = (change.thenMap prior).thenMap first.name := congrArg (fun map => map.thenMap first.name) parameters
      _ = change.thenMap (prior.thenMap first.name) := Map.equal_of_apply_eq fun _ => rfl
  · let oldRead := (Russell.decoded.reindexFamilyMap first.name).value
    let nextRead := (Russell.decoded.reindexFamilyMap next.name).value
    calc
      observeMember nextMember = newTerm.name.thenMap nextRead := observe_lift later next.name newTerm.name newAt
      _ = newTerm.name.thenMap (square.value.thenMap oldRead) := congrArg newTerm.name.thenMap observe.symm
      _ = (newTerm.name.thenMap square.value).thenMap oldRead := Map.equal_of_apply_eq fun _ => rfl
      _ = (change.thenMap oldTerm.name).thenMap oldRead := congrArg (fun map => map.thenMap oldRead) named
      _ = change.thenMap (oldTerm.name.thenMap oldRead) := Map.equal_of_apply_eq fun _ => rfl
      _ = change.thenMap (observeMember oldMember) :=
        congrArg change.thenMap (observe_lift prior first.name oldTerm.name oldAt).symm

/-- In the ordinary decoded historical binding, the membership replay
uses the very same canonical comparison as reopening its declaration. -/
theorem of_decoded_square (names : next.name = base.thenMap first.name)
    (parameters : later.thenMap base = change.thenMap prior)
    (named : newTerm.name.thenMap (decodedSquare first next names).value = change.thenMap oldTerm.name) :
    Reads change (OldValue) (NextValue) :=
  of_observing_square change first next prior later oldTerm newTerm oldAt newAt
    (decodedSquare first next names) (SignatureLocatedSourceReindex.decodedSquare_lift first next names)
    names (decodedSquare_observe base first next names) parameters named

end Decoded

section Fresh

open SignatureDeclaredVariableReplay (bindMap boundTerm_along)

variable (change : Map Y X) (first : Term X russellUniverse.{u}) (next : Term Y russellUniverse.{u})
  (names : next.name = change.thenMap first.name)

local notation "OldType" => TypeAt.here (TypeForm.decoded first)
local notation "NextType" => TypeAt.here (TypeForm.decoded next)
local notation "Selected" => decodedSquare first next names
local notation "BinderMap" => bindMap (TypeForm.decoded first) (TypeForm.decoded next) change Selected

/-- The actual two newest variables of decoded declarations replay
their erasure along the chosen map of the two extended contexts. -/
theorem fresh_variable :
    Reads (BinderMap).value (Value.boundVariable (OldType)) (Value.boundVariable (NextType)) := by
  let oldParameter := (OldType).atCurrent.projection.thenMap (OldType).parameters
  let nextParameter := (NextType).atCurrent.projection.thenMap (NextType).parameters
  have parameters : nextParameter.thenMap change = (BinderMap).value.thenMap oldParameter := by
    apply Map.equal_of_apply_eq
    intro degree point
    exact ((BinderMap).over point).symm
  have named : (Value.boundTerm (NextType)).name.thenMap (Selected).value =
      (BinderMap).value.thenMap (Value.boundTerm (OldType)).name :=
    (boundTerm_along (TypeForm.decoded first) (TypeForm.decoded next) change (Selected)).symm
  exact of_decoded_square (BinderMap).value first next oldParameter nextParameter
    (Value.boundTerm (OldType)) (Value.boundTerm (NextType)) (Value.boundTerm_over (OldType))
    (Value.boundTerm_over (NextType)) names parameters named

end Fresh

section Weakening

private theorem across_square {R : Presheaf.{v}} {change : Map Δ Γ}
    {first : Map X Γ} {later : Map Y Δ} (square : FamilyMap later first change)
    {old : Map Γ R} {next : Map Δ R} (same : next = change.thenMap old) :
    later.thenMap next = square.value.thenMap (first.thenMap old) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply (later.apply point)) same).trans
    (congrArg old.apply (square.over point).symm)

/-- The exact native member charts also replay when later declarations
weaken both variables along a commuting square of their scopes. -/
theorem Reads.weaken {change : Map Δ Γ} {first : Map X Γ} {later : Map Y Δ}
    (square : FamilyMap later first change) {old : Value Γ} {next : Value Δ} (reads : Reads change old next) :
    Reads square.value (old.weaken first) (next.weaken later) := by
  obtain ⟨_, oldMember, _, nextMember, firstRead, nextRead, paired⟩ := reads.members
  obtain ⟨_, oldWeakened, oldRead, oldChart⟩ :=
    SignatureLexicalChartReindex.eraseCore_weaken_member first firstRead
  obtain ⟨_, nextWeakened, nextRead, nextChart⟩ :=
    SignatureLexicalChartReindex.eraseCore_weaken_member later nextRead
  refine ⟨reads.bound.weaken square, ⟨_, oldWeakened, _, nextWeakened, oldRead, nextRead, ?_, ?_⟩⟩
  · exact nextChart.code_exact.trans ((across_square square paired.code_exact).trans
      (congrArg square.value.thenMap oldChart.code_exact.symm))
  · exact nextChart.observed.trans ((across_square square paired.observed).trans
      (congrArg square.value.thenMap oldChart.observed.symm))

end Weakening

end
end NatCubical.Glue.Sections.SignatureBoundDecodedReplay
