import CubicalRecursiveKanJudgements

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open BoundSides (CubeSub)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open RecursiveKanJudgements (Codes)
open ScheduledRussellProducts (Small)

/-- The quotient removes exactly the distinctions that no checked
comparison can observe. It retains the original presheaf of values. -/
def CodeSetoid (original : Language) (d : Nat) : Setoid (original.Code d) where
  r a b := original.denote a = original.denote b
  iseqv := ⟨fun _ => rfl, fun equal => equal.symm, fun first next => first.trans next⟩

abbrev Code (original : Language) (d : Nat) := Quotient (CodeSetoid original d)

def quote (original : Language) (code : original.Code d) : Code original d :=
  Quotient.mk _ code

def denote (original : Language) (code : Code original d) : original.family.At d :=
  Quotient.lift original.denote (fun _ _ equal => equal) code

theorem denote_injective (original : Language) {left right : Code original d}
    (same : denote original left = denote original right) : left = right := by
  revert same
  refine Quotient.inductionOn₂ left right ?_
  intro a b same
  exact Quotient.sound same

def rename (original : Language) (code : Code original d) (sub : CubeSub d e) : Code original e :=
  Quotient.lift (fun value => quote original (original.rename value sub))
    (fun a b same => Quotient.sound (by
      change original.denote (original.rename a sub) = original.denote (original.rename b sub)
      rw [original.rename_denote, original.rename_denote]
      exact congrArg (fun value => original.family.restrict value sub) same)) code

theorem rename_denote (original : Language) (code : Code original d) (sub : CubeSub d e) :
    denote original (rename original code sub) = original.family.restrict (denote original code) sub :=
  Quotient.inductionOn code (fun value => original.rename_denote value sub)

def equal (original : Language) (left right : Code original d) : Bool :=
  Quotient.liftOn₂ left right original.equal fun first next first' next' sameFirst sameNext => by
    apply Bool.eq_iff_iff.mpr
    change original.denote first = original.denote first' at sameFirst
    change original.denote next = original.denote next' at sameNext
    rw [original.equal_iff, original.equal_iff, sameFirst, sameNext]

theorem equal_iff (original : Language) (left right : Code original d) :
    equal original left right = true ↔ denote original left = denote original right :=
  Quotient.inductionOn₂ left right (fun a b => original.equal_iff a b)

def language (original : Language) : Language where
  family := original.family
  Code := Code original
  denote := denote original
  rename := rename original
  rename_denote := rename_denote original
  equal := equal original
  equal_iff := equal_iff original
  derivation value := .given (denote original value)

theorem rename_identity (original : Language) (code : Code original d) :
    rename original code CubeSub.identity = code :=
  denote_injective original ((rename_denote original code CubeSub.identity).trans (original.family.identity _))

theorem rename_compose (original : Language) (code : Code original d)
    (first : CubeSub d e) (next : CubeSub e f) :
    rename original (rename original code first) next = rename original code (first.thenDo next) := by
  apply denote_injective original
  rw [rename_denote, rename_denote, rename_denote, original.family.compose]

theorem rename_equivalent (original : Language) (code : Code original d)
    {first next : CubeSub d e} (same : CubeEquivalent first next) :
    rename original code first = rename original code next :=
  denote_injective original ((rename_denote original code first).trans
    ((original.family.congruent _ same).trans (rename_denote original code next).symm))

def encode {source target : Language} (map : CodedMap source target) (code : Code source d) : Code target d :=
  Quotient.lift (fun value => quote target (map.encode value)) (fun a b same => Quotient.sound (by
    change target.denote (map.encode a) = target.denote (map.encode b)
    rw [map.sound, map.sound]
    exact congrArg map.map.apply same)) code

theorem encode_sound {source target : Language} (map : CodedMap source target) (code : Code source d) :
    denote target (encode map code) = map.map.apply (denote source code) :=
  Quotient.inductionOn code (fun value => map.sound value)

def reifyMap {source target : Language} (original : CodedMap source target) :
    CodedMap (language source) (language target) where
  map := original.map
  encode := encode original
  sound := encode_sound original

abbrev codes {target : Language} {type : Small target.family} (original : Codes target type) :
    Codes (language target) type where
  Code := Code original.language
  denote := denote original.language
  rename := rename original.language
  rename_denote := rename_denote original.language
  equal := equal original.language
  equal_iff := equal_iff original.language
  encode := encode original.projection
  sound := encode_sound original.projection

def quoteRow {source : Language} (row : Row source d) : Row (language source) d :=
  ⟨row.guard, quote source row.line⟩

def quoteBox {source target : Language} (raw : RawBox source target d) :
    RawBox (language source) (language target) d :=
  ⟨quote target raw.parameter, quote source raw.cap, raw.rows.map quoteRow⟩

theorem valid_quote_iff {source target : Language} (map : CodedMap source target)
    (raw : RawBox source target d) :
    RawBox.Valid (reifyMap map) (quoteBox raw) ↔ RawBox.Valid map raw := by
  constructor
  · intro verified
    refine ⟨verified.capAt, ?_, ?_, ?_⟩
    · intro row listed
      exact verified.lower (quoteRow row) (List.mem_map.mpr ⟨row, listed, rfl⟩)
    · intro row listed
      exact verified.overLine (quoteRow row) (List.mem_map.mpr ⟨row, listed, rfl⟩)
    · exact List.pairwise_map.mp verified.agrees
  · intro verified
    refine ⟨verified.capAt, ?_, ?_, ?_⟩
    · intro row listed
      obtain ⟨old, prior, rfl⟩ := List.mem_map.mp listed
      exact verified.lower old prior
    · intro row listed
      obtain ⟨old, prior, rfl⟩ := List.mem_map.mp listed
      exact verified.overLine old prior
    · exact List.pairwise_map.mpr verified.agrees

theorem check_quote {source target : Language} (map : CodedMap source target)
    (raw : RawBox source target d) :
    (quoteBox raw).check (reifyMap map) = raw.check map := by
  apply Bool.eq_iff_iff.mpr
  rw [RawBox.check_iff, RawBox.check_iff, valid_quote_iff]

theorem checked_box_quote {source target : Language} {map : CodedMap source target}
    {raw : RawBox source target d} (first : RawBox.Checked map raw)
    (next : RawBox.Checked (reifyMap map) (quoteBox raw)) : first.box = next.box := by
  refine Box.ext_components (first.parameter_exact.trans next.parameter_exact.symm) ?_
    (first.cap_exact.trans next.cap_exact.symm) ?_
  · apply Extent.ext_holds
    intro e sub
    constructor
    · intro active
      obtain ⟨row, listed, onRow⟩ := (first.extent_exact sub).mp active
      exact (next.extent_exact sub).mpr ⟨quoteRow row, List.mem_map.mpr ⟨row, listed, rfl⟩, onRow⟩
    · intro active
      obtain ⟨row, listed, onRow⟩ := (next.extent_exact sub).mp active
      obtain ⟨original, prior, rfl⟩ := List.mem_map.mp listed
      exact (first.extent_exact sub).mpr ⟨original, prior, onRow⟩
  · intro e sub before after
    obtain ⟨row, listed, onRow⟩ := (first.extent_exact sub).mp before
    exact (first.row_exact sub before row listed onRow).trans
      (next.row_exact sub after (quoteRow row) (List.mem_map.mpr ⟨row, listed, rfl⟩) onRow).symm

end NatCubical.Glue.Sections.FaithfulCodeQuotient
