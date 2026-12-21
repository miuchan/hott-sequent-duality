import CubicalSignatureLexicalChartReindex
import CubicalSignatureKaposiKovacsDisplayedPathOverChange

namespace NatCubical.Glue.Sections.SignatureMemberChartDescent

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Term)
open SignatureLexicalChartReindex (MemberChart observeMember member_name_of_observe)
open SignatureKaposiKovacsDisplayedExternal (liftMap)

universe u a b c

noncomputable section

section Maps

variable {A : Presheaf.{a}} {B : Presheaf.{b}} {R : Presheaf.{c}} (change : Map B A)

abbrev DegreewiseSurjective :=
  ∀ d : Nat, Function.Surjective (change.apply (d := d))

/-- Compare actual presheaf values, in every contextual degree. -/
def ConstantOnFibers (read : Map B R) : Prop :=
  ∀ {d : Nat} {first next : B.At d},
    change.apply first = change.apply next → read.apply first = read.apply next

variable (onto : DegreewiseSurjective change)

private def chosen {d : Nat} (point : A.At d) : B.At d :=
  Classical.choose (onto d point)

private theorem chosen_exact {d : Nat} (point : A.At d) :
    change.apply (chosen change onto point) = point :=
  Classical.choose_spec (onto d point)

/-- Choose one sample per fibre. Naturality compares the restriction
of that sample with the separately chosen sample of the restricted
base cube, using fibrewise equality of the complete reads. -/
def descendMap (read : Map B R) (common : ConstantOnFibers change read) : Map A R where
  apply point := read.apply (chosen change onto point)
  natural point sub := by
    let sample := chosen change onto point
    let next := chosen change onto (A.restrict point sub)
    have paired : change.apply (B.restrict sample sub) = change.apply next :=
      (change.natural sample sub).symm.trans
        ((congrArg (fun value => A.restrict value sub) (chosen_exact change onto point)).trans
          (chosen_exact change onto (A.restrict point sub)).symm)
    exact (read.natural sample sub).trans (common paired)

theorem descendMap_at (read : Map B R) (common : ConstantOnFibers change read) {d : Nat} (point : B.At d) :
    (descendMap change onto read common).apply (change.apply point) = read.apply point :=
  common (chosen_exact change onto (change.apply point))

theorem descendMap_reads (read : Map B R) (common : ConstantOnFibers change read) :
    change.thenMap (descendMap change onto read common) = read :=
  Map.equal_of_apply_eq (descendMap_at change onto read common)

include onto in
theorem precompose_injective : Function.Injective (fun (name : Map A R) => change.thenMap name) := by
  intro first last agreed
  apply Map.equal_of_apply_eq
  intro d point
  let sample := chosen change onto point
  have selected := chosen_exact change onto point
  have observed := congrArg (fun (map : Map B R) => map.apply sample) agreed
  exact (congrArg first.apply selected).symm.trans (observed.trans (congrArg last.apply selected))

theorem constant_of_precompose (read : Map A R) :
    ConstantOnFibers change (change.thenMap read) :=
  fun equal => congrArg read.apply equal

include onto in
theorem map_descends_iff (read : Map B R) :
    (∃ name : Map A R, change.thenMap name = read) ↔ ConstantOnFibers change read := by
  constructor
  · rintro ⟨name, rfl⟩
    exact constant_of_precompose change name
  · intro common
    exact ⟨descendMap change onto read common, descendMap_reads change onto read common⟩

end Maps

section Members

variable {Γ Δ : Context.{u}} (change : Map Δ Γ)
  {code : Map Γ russellUniverse.{u}} {shifted : Map Δ russellUniverse.{u}}
  (target : MemberAt shifted) (named : shifted = change.thenMap code)

theorem observe_projection {X : Context.{u}} {type : Map X russellUniverse.{u}} (member : MemberAt type) :
    (observeMember member).thenMap Russell.decoded.projection = type := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((Russell.decoded.reindexFamilyMap type).over (member.term.name.apply point)).trans
    (congrArg type.apply (member.atParameter point))

/-- A descended whole observation also determines the underlying
Russell code, since the native decoded projection reads that code. -/
theorem shifted_constant (common : ConstantOnFibers change (observeMember target)) :
    ConstantOnFibers change shifted := by
  intro d first next same
  have names := observe_projection target
  have before := congrArg (fun map => map.apply first) names
  have after := congrArg (fun map => map.apply next) names
  exact before.symm.trans ((congrArg Russell.decoded.projection.apply (common same)).trans after)

variable (onto : DegreewiseSurjective change)
  (common : ConstantOnFibers change (observeMember target))

private abbrev descended := descendMap change onto (observeMember target) common

include named in
private theorem descended_over {d : Nat} (point : Γ.At d) :
    Russell.decoded.projection.apply ((descended change target onto common).apply point) = code.apply point := by
  let sample := chosen change onto point
  have read := congrArg (fun map => map.apply sample) (observe_projection target)
  have expected := congrArg (fun map => map.apply sample) named
  exact read.trans (expected.trans (congrArg code.apply (chosen_exact change onto point)))

/-- Descend the exact target member through the decoded pullback.
Only the presheaf map uses choices. Its named section is fixed by
the universal observation and the actual source parameter. -/
def descendedMember : MemberAt code :=
  let pull := Russell.decoded.reindexLift code
  let name := liftMap pull (Map.identityMap Γ) (descended change target onto common)
    (descended_over change target named onto common)
  ⟨Term.named name, fun point => pull.lift_parameter point ((descended change target onto common).apply point)
    (descended_over change target named onto common point)⟩

theorem descendedMember_observation :
    observeMember (descendedMember change target named onto common) = descended change target onto common := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (Russell.decoded.reindexLift code).lift_value point ((descended change target onto common).apply point)
    (descended_over change target named onto common point)

theorem descendedMember_chart :
    MemberChart change (descendedMember change target named onto common) target :=
  ⟨named, (descendMap_reads change onto (observeMember target) common).symm.trans
    (congrArg change.thenMap (descendedMember_observation change target named onto common).symm)⟩

/-- The native target section itself projects to the descended native
name. The equality of universal observations fixes the lift uniquely. -/
theorem descendedMember_decoded :
    (show MemberAt (change.thenMap code) from named ▸ target).term.name.thenMap
        (SignatureLexical.decodedMap change code).value =
      change.thenMap (descendedMember change target named onto common).term.name := by
  let original := descendedMember change target named onto common
  have eq := (descendedMember_chart change target named onto common).recovers change
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => (SignatureLexical.decodedMap change code).value.apply (map.apply point)) eq).trans
    (SignatureLexical.member_reads change code (change.thenMap original.term.name)
      (fun entry => original.atParameter (change.apply entry)) point)

theorem constant_of_chart {source : MemberAt code} (chart : MemberChart change source target) :
    ConstantOnFibers change (observeMember target) := by
  rw [chart.observed]
  exact constant_of_precompose change (observeMember source)

include named onto in
theorem member_descends_iff :
    (∃ source : MemberAt code, MemberChart change source target) ↔ ConstantOnFibers change (observeMember target) := by
  constructor
  · rintro ⟨_, chart⟩
    exact constant_of_chart change target chart
  · intro equal
    exact ⟨descendedMember change target named onto equal, descendedMember_chart change target named onto equal⟩

include onto in
/-- Descent fixes the literal native term name. Distinct derivation
syntax for that name is permitted. -/
theorem member_name_unique {first next : MemberAt code}
    (before : MemberChart change first target) (after : MemberChart change next target) :
    first.term.name = next.term.name :=
  member_name_of_observe first next (precompose_injective change onto (before.observed.symm.trans after.observed))

/-- If a source code is not specified, the exact member also dictates
which Russell code descends. -/
def descendedCode : Map Γ russellUniverse.{u} :=
  descendMap change onto shifted (shifted_constant change target common)

theorem descendedCode_exact :
    shifted = change.thenMap (descendedCode change target onto common) :=
  (descendMap_reads change onto shifted (shifted_constant change target common)).symm

include onto in
theorem member_descends_on_some_code_iff :
    (∃ (sourceCode : Map Γ russellUniverse.{u}) (source : MemberAt sourceCode), MemberChart change source target) ↔
      ConstantOnFibers change (observeMember target) := by
  constructor
  · rintro ⟨_, _, linked⟩
    exact constant_of_chart change target linked
  · intro agrees
    let sourceCode := descendedCode change target onto agrees
    have name : shifted = change.thenMap sourceCode := descendedCode_exact change target onto agrees
    obtain ⟨source, chart⟩ := (member_descends_iff change target name onto).mpr agrees
    exact ⟨sourceCode, source, chart⟩


/-- Different complete observations on one fibre prevent descent. -/
theorem no_member_descent_of_split_fibre {degree : Nat} {first next : Δ.At degree}
    (paired : change.apply first = change.apply next)
    (separate : (observeMember target).apply first ≠ (observeMember target).apply next) :
    ¬ ∃ (sourceCode : Map Γ russellUniverse.{u}) (source : MemberAt sourceCode), MemberChart change source target := by
  rintro ⟨_, _, chart⟩
  exact separate (constant_of_chart change target chart paired)


end Members

namespace TwoPointExample

open SignatureSurface (SectionAt)
open SignatureKaposiKovacsDisplayedPathOverChange (classify_decoded)

private def discrete (points : Type 1) : Context.{0} where
  At _ := points
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

abbrev base := discrete (ULift.{1} Unit)
abbrev doubled := discrete (ULift.{1} Bool)

def projection : Map doubled base := ⟨fun _ => ULift.up (), fun _ _ => rfl⟩

theorem projection_surjective : DegreewiseSurjective projection := by
  intro degree point
  exact ⟨ULift.up false, congrArg ULift.up (Unit.ext _ _)⟩

private def terminal (X : Context.{0}) : Map X PresheafNat.terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private def naturals (X : Context.{0}) : Fibrant.{1,0} X :=
  PresheafNat.fibrantNat.reindex (terminal X)

def sourceCode : Map base russellUniverse.{0} := (naturals base).classify
def targetCode : Map doubled russellUniverse.{0} := (naturals doubled).classify

theorem targetCode_exact : targetCode = projection.thenMap sourceCode := by
  have chosen : (naturals base).reindex projection = naturals doubled :=
    (PresheafNat.fibrantNat.reindex_compose (terminal base) projection).trans
      (congrArg PresheafNat.fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl))
  exact (congrArg Fibrant.classify chosen).symm.trans (StrictSmallDisplayedPaths.classify_change _ _)

private def native : SectionAt (naturals doubled) :=
  ⟨Term.named ⟨fun point => ⟨point, (if point.down then 1 else 0 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- The actual valid target section observes the two numerals. -/
def targetMember : MemberAt targetCode :=
  cast (congrArg SectionAt (Russell.decodeFibrant_classify (naturals doubled)).symm) native

private theorem cast_observe_classifier {X : Context.{0}} {code : Map X russellUniverse.{0}} {F : Fibrant.{1,0} X}
    (family : Russell.decodeFibrant code = F) (member : SectionAt F) :
    observeMember (cast (congrArg SectionAt family.symm) member) =
      member.term.name.thenMap (Russell.classifyTotal F).value := by
  cases family
  exact congrArg member.term.name.thenMap (classify_decoded code).symm

private theorem payload {d : Nat} {first next : Russell.decoded.{0}.total.At d} (same : first = next) :
    HEq first.2 next.2 := by cases same; rfl

theorem two_points_differ :
    (observeMember targetMember).apply (d := 0) (ULift.up false) ≠
    (observeMember targetMember).apply (d := 0) (ULift.up true) := by
  intro same
  have reads : observeMember targetMember = native.term.name.thenMap (Russell.classifyTotal (naturals doubled)).value :=
    cast_observe_classifier (Russell.decodeFibrant_classify (naturals doubled)) native
  rw [reads] at same
  have first := Russell.classifyTotal_value (naturals doubled) (native.term.name.apply (d := 0) (ULift.up false))
  have next := Russell.classifyTotal_value (naturals doubled) (native.term.name.apply (d := 0) (ULift.up true))
  have exact : HEq (0 : Nat) (1 : Nat) := first.symm.trans ((payload same).trans next)
  exact Nat.noConfusion (eq_of_heq exact)

/-- Surjectivity and exact transport of the type code do not force
this 0/1 section to descend. -/
theorem no_descent :
    ¬ ∃ (code : Map base russellUniverse.{0}) (member : MemberAt code), MemberChart projection member targetMember :=
  no_member_descent_of_split_fibre projection targetMember (degree := 0) (first := ULift.up false)
    (next := ULift.up true) rfl two_points_differ

end TwoPointExample

end
end NatCubical.Glue.Sections.SignatureMemberChartDescent
