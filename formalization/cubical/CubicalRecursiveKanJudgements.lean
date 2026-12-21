import CubicalCheckedKanJudgement

namespace NatCubical.Glue.Sections.RecursiveKanJudgements

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open ScheduledRussellProducts (Small)
open JudgementCompiler (Value JudgementResult)

structure Codes (target : Language) (type : Small target.family) where
  Code : Nat → Type
  denote : {d : Nat} → Code d → type.family.total.At d
  rename : {d e : Nat} → Code d → CubeSub d e → Code e
  rename_denote : ∀ {d e} (code : Code d) (sub : CubeSub d e),
    denote (rename code sub) = type.family.total.restrict (denote code) sub
  equal : {d : Nat} → Code d → Code d → Bool
  equal_iff : ∀ {d} (first next : Code d), equal first next = true ↔ denote first = denote next
  encode : {d : Nat} → Code d → target.Code d
  sound : ∀ {d} (code : Code d),
    target.denote (encode code) = type.family.projection.apply (denote code)

namespace Codes

variable {target : Language} {type : Small target.family} (codes : Codes target type)

abbrev language : Language where
  family := type.family.total
  Code := codes.Code
  denote := codes.denote
  rename := codes.rename
  rename_denote := codes.rename_denote
  equal := codes.equal
  equal_iff := codes.equal_iff
  derivation code := .given (codes.denote code)

abbrev projection : CodedMap codes.language target where
  map := type.family.projection
  encode := codes.encode
  sound := codes.sound

/-- A field retains the ordinary code used in comparisons and the
actual graph which produces its checked member. -/
structure Field (d : Nat) where
  code : codes.Code d
  derive : Value type.family.total (codes.denote code)

/-- The rows of a checked subexpression keep one actual derivation
for every written side line. -/
structure RowFields (d : Nat) where
  rows : List (Row codes.language d)
  derive : ∀ i : Fin rows.length, Value type.family.total (codes.denote (rows.get i).line)

def RowFields.nil : codes.RowFields d := ⟨[], fun index => Fin.elim0 index⟩

def RowFields.cons {codes : Codes target type} (face : Dimension d) (line : codes.Field (d+1))
    (tail : codes.RowFields d) : codes.RowFields d where
  rows := ⟨face, line.code⟩ :: tail.rows
  derive index := Fin.cases line.derive (fun old => tail.derive old) index

end Codes

/-- A local operation reifies the chosen composition of one accepted
finite box. It need not inspect or execute any surrounding derivation. -/
structure Kernel {target : Language} {type : Small target.family} (codes : Codes target type) where
  result : {d : Nat} → (raw : RawBox codes.language target d) → RawBox.Valid codes.projection raw → codes.Code d
  result_exact : ∀ {d} (raw : RawBox codes.language target d) (valid : RawBox.Valid codes.projection raw),
    let checked := raw.certify codes.projection ((raw.check_iff codes.projection).mpr valid)
    codes.denote (result raw valid) = type.kan.compose checked.box checked.allowed

namespace Kernel

variable {target : Language} {type : Small target.family} {codes : Codes target type} (kernel : Kernel codes)

def finish (base : target.Code (d+1)) (cap : codes.Field d) (sides : codes.RowFields d)
    (valid : RawBox.Valid codes.projection ⟨base, cap.code, sides.rows⟩) : codes.Field d :=
  let raw : RawBox codes.language target d := ⟨base, cap.code, sides.rows⟩
  let passed := (raw.check_iff codes.projection).mpr valid
  let plain := raw.certify codes.projection passed
  let field := raw.certifyWith codes.projection passed cap.derive sides.derive
  let both := (CheckedBoxComparison.compare_iff_box plain plain).mpr rfl
  let sameBox := (CheckedBoxComparison.compare_iff_box plain field).mp both
  let exactValue := (kernel.result_exact raw valid).trans (type.kan.compose_equal sameBox _ _)
  ⟨kernel.result raw valid, exactValue.symm ▸ field.compose type.kan⟩

theorem finish_code (base : target.Code (d+1)) (cap : codes.Field d) (sides : codes.RowFields d)
    (valid : RawBox.Valid codes.projection ⟨base, cap.code, sides.rows⟩) :
    (kernel.finish base cap sides valid).code = kernel.result ⟨base, cap.code, sides.rows⟩ valid :=
  rfl

theorem finish_value (base : target.Code (d+1)) (cap : codes.Field d) (sides : codes.RowFields d)
    (valid : RawBox.Valid codes.projection ⟨base, cap.code, sides.rows⟩) :
    let raw : RawBox codes.language target d := ⟨base, cap.code, sides.rows⟩
    let box := raw.certify codes.projection ((raw.check_iff codes.projection).mpr valid)
    codes.denote (kernel.finish base cap sides valid).code = type.kan.compose box.box box.allowed :=
  kernel.result_exact _ _

end Kernel

mutual

inductive Term {target : Language} {type : Small target.family} (codes : Codes target type) : Nat → Type
  | given : codes.Code d → Term codes d
  | compose : target.Code (d+1) → Term codes d → Sides codes d → Term codes d

inductive Sides {target : Language} {type : Small target.family} (codes : Codes target type) : Nat → Type
  | nil : Sides codes d
  | cons : Dimension d → Term codes (d+1) → Sides codes d → Sides codes d

end

variable {target : Language} {type : Small target.family} {codes : Codes target type}

mutual

def Term.infer (kernel : Kernel codes) : Term codes d → Option (codes.Field d)
  | .given code => some ⟨code, .given (codes.denote code)⟩
  | .compose base cap sides => do
    let cap ← cap.infer kernel
    let sides ← sides.infer kernel
    let raw : RawBox codes.language target _ := ⟨base, cap.code, sides.rows⟩
    if accepted : raw.check codes.projection = true then
      some (kernel.finish base cap sides ((raw.check_iff codes.projection).mp accepted))
    else none

def Sides.infer (kernel : Kernel codes) : Sides codes d → Option (codes.RowFields d)
  | .nil => some (Codes.RowFields.nil codes)
  | .cons face line rest => do
    let line ← line.infer kernel
    let rest ← rest.infer kernel
    return rest.cons face line

end

mutual

/-- The declarative rule uses the actual finite boundary predicate at
every composition node and the kernel's selected code at that node. -/
inductive Term.Synthesizes (kernel : Kernel codes) : {d : Nat} → Term codes d → codes.Code d → Prop
  | given (code : codes.Code d) : Term.Synthesizes kernel (.given code) code
  | compose (base : target.Code (d+1))
      {cap : Term codes d} {sides : Sides codes d} {capCode : codes.Code d} {rows : List (Row codes.language d)} :
      Term.Synthesizes kernel cap capCode → Sides.Synthesizes kernel sides rows →
      (valid : RawBox.Valid codes.projection ⟨base, capCode, rows⟩) →
      Term.Synthesizes kernel (.compose base cap sides) (kernel.result ⟨base, capCode, rows⟩ valid)

inductive Sides.Synthesizes (kernel : Kernel codes) : {d : Nat} → Sides codes d → List (Row codes.language d) → Prop
  | nil : Sides.Synthesizes kernel .nil []
  | cons (face : Dimension d) {line : Term codes (d+1)} {tail : Sides codes d}
      {lineCode : codes.Code (d+1)} {rows : List (Row codes.language d)} :
      Term.Synthesizes kernel line lineCode → Sides.Synthesizes kernel tail rows →
      Sides.Synthesizes kernel (.cons face line tail) (⟨face, lineCode⟩ :: rows)

end

mutual

theorem Term.infer_iff (kernel : Kernel codes) :
    (term : Term codes d) → (code : codes.Code d) →
      (∃ field, term.infer kernel = some field ∧ field.code = code) ↔ Term.Synthesizes kernel term code
  | .given original, code => by
    constructor
    · rintro ⟨field, found, same⟩
      have fieldEq := Option.some.inj found
      cases fieldEq
      cases same
      exact .given _
    · intro derives
      cases derives
      exact ⟨_, rfl, rfl⟩
  | .compose base cap sides, code => by
    constructor
    · rintro ⟨field, found, same⟩
      cases capFound : cap.infer kernel with
      | none => simp [Term.infer, capFound] at found
      | some capField =>
        cases sidesFound : sides.infer kernel with
        | none => simp [Term.infer, capFound, sidesFound] at found
        | some rowFields =>
          let raw : RawBox codes.language target _ := ⟨base, capField.code, rowFields.rows⟩
          by_cases passed : raw.check codes.projection = true
          · have valid := (raw.check_iff codes.projection).mp passed
            have exactField : some (kernel.finish base capField rowFields valid) = some field := by
              simpa [Term.infer, capFound, sidesFound, raw, passed] using found
            have exactCode := (congrArg Codes.Field.code (Option.some.inj exactField)).trans same
            rw [kernel.finish_code] at exactCode
            rw [← exactCode]
            exact .compose base
              ((Term.infer_iff kernel cap capField.code).mp ⟨capField, capFound, rfl⟩)
              ((Sides.infer_iff kernel sides rowFields.rows).mp ⟨rowFields, sidesFound, rfl⟩)
              valid
          · simp [Term.infer, capFound, sidesFound, raw, passed] at found
    · intro derives
      cases derives with
      | compose _ capReady sideReady valid =>
        obtain ⟨capField, capFound, rfl⟩ := (Term.infer_iff kernel cap _).mpr capReady
        obtain ⟨rowFields, sidesFound, rfl⟩ := (Sides.infer_iff kernel sides _).mpr sideReady
        have passed := (RawBox.check_iff codes.projection _).mpr valid
        exact ⟨kernel.finish base capField rowFields valid,
          by simp [Term.infer, capFound, sidesFound, passed], rfl⟩

theorem Sides.infer_iff (kernel : Kernel codes) :
    (sides : Sides codes d) → (rows : List (Row codes.language d)) →
      (∃ compiled, sides.infer kernel = some compiled ∧ compiled.rows = rows) ↔ Sides.Synthesizes kernel sides rows
  | .nil, rows => by
    constructor
    · rintro ⟨field, found, same⟩
      cases Option.some.inj found
      cases same
      exact .nil
    · intro derives
      cases derives
      exact ⟨_, rfl, rfl⟩
  | .cons face line tail, rows => by
    constructor
    · rintro ⟨field, found, same⟩
      cases lineFound : line.infer kernel with
      | none => simp [Sides.infer, lineFound] at found
      | some lineField =>
        cases tailFound : tail.infer kernel with
        | none => simp [Sides.infer, lineFound, tailFound] at found
        | some tailField =>
          have exactField : some (Codes.RowFields.cons face lineField tailField) = some field := by
            simpa [Sides.infer, lineFound, tailFound] using found
          have exactRows := (congrArg Codes.RowFields.rows (Option.some.inj exactField)).trans same
          rw [← exactRows]
          exact .cons face ((Term.infer_iff kernel line _).mp ⟨lineField, lineFound, rfl⟩)
            ((Sides.infer_iff kernel tail _).mp ⟨tailField, tailFound, rfl⟩)
    · intro derives
      cases derives with
      | cons _ lineReady tailReady =>
        obtain ⟨lineField, lineFound, rfl⟩ := (Term.infer_iff kernel line _).mpr lineReady
        obtain ⟨tailField, tailFound, rfl⟩ := (Sides.infer_iff kernel tail _).mpr tailReady
        exact ⟨tailField.cons face lineField, by simp [Sides.infer, lineFound, tailFound], rfl⟩

end

theorem Term.accepted (kernel : Kernel codes) (term : Term codes d) :
    (term.infer kernel).isSome = true ↔ ∃ code, Term.Synthesizes kernel term code := by
  constructor
  · intro found
    obtain ⟨field, exactField⟩ := Option.isSome_iff_exists.mp found
    exact ⟨field.code, (term.infer_iff kernel field.code).mp ⟨field, exactField, rfl⟩⟩
  · rintro ⟨code, derivation⟩
    obtain ⟨field, exactField, _⟩ := (term.infer_iff kernel code).mpr derivation
    exact Option.isSome_of_eq_some exactField

abbrev rowObservations (codes : Codes target type) (rows : List (Row codes.language d)) :=
  rows.map (fun row => (row.guard, codes.denote row.line))

/-- Row presentations observe their actual extents and interpreted lines. -/
abbrev rowExtentObservations (codes : Codes target type) (rows : List (Row codes.language d)) :=
  rows.map (fun row => (Extent.formula row.guard, codes.denote row.line))

private theorem rowObservations_extent {first next : List (Row codes.language d)}
    (same : rowObservations codes first = rowObservations codes next) :
    rowExtentObservations codes first = rowExtentObservations codes next := by
  have projected := congrArg
    (List.map (fun item : Dimension d × type.family.total.At (d+1) => (Extent.formula item.1, item.2))) same
  simpa only [rowObservations, rowExtentObservations, List.map_map, Function.comp_def] using projected

private theorem matching {first next : List (Row codes.language d)}
    (same : rowExtentObservations codes first = rowExtentObservations codes next) (row : Row codes.language d) (listed : row ∈ first) :
    ∃ other ∈ next, Extent.formula other.guard = Extent.formula row.guard ∧ codes.denote other.line = codes.denote row.line := by
  have image : (Extent.formula row.guard, codes.denote row.line) ∈ rowExtentObservations codes first := List.mem_map.mpr ⟨row, listed, rfl⟩
  rw [same] at image
  obtain ⟨other, member, equal⟩ := List.mem_map.mp image
  exact ⟨other, member, Prod.mk.inj equal⟩

private theorem preservedBoundary {first next : RawBox codes.language target d}
    (valid : RawBox.Valid codes.projection first)
    (sameBase : target.denote first.parameter = target.denote next.parameter)
    (sameCap : codes.denote first.cap = codes.denote next.cap)
    (sameRows : rowExtentObservations codes first.rows = rowExtentObservations codes next.rows) :
    RawBox.Valid codes.projection next := by
  let checked := first.certify codes.projection ((first.check_iff codes.projection).mpr valid)
  constructor
  · change type.family.projection.apply (codes.denote next.cap) =
      target.family.restrict (target.denote next.parameter) (CubeSub.close false)
    rw [← sameCap, ← sameBase]
    exact valid.capAt
  · intro row listed e sub active
    obtain ⟨p, member, face, line⟩ := matching sameRows.symm row listed
    have was : (Extent.formula p.guard).holds sub := face.symm ▸ active
    have reads := valid.lower p member sub was
    change type.family.total.restrict (type.family.total.restrict (codes.denote row.line) sub.lift)
      (CubeSub.close false) = type.family.total.restrict (codes.denote next.cap) sub
    rw [← line, ← sameCap]
    exact reads
  · intro row listed e sub active
    obtain ⟨p, member, face, line⟩ := matching sameRows.symm row listed
    have was : (Extent.formula p.guard).holds sub := face.symm ▸ active
    change type.family.projection.apply (type.family.total.restrict (codes.denote row.line) sub.lift) =
      target.family.restrict (target.denote next.parameter) sub.lift
    rw [← line, ← sameBase]
    exact valid.overLine p member sub was
  · apply List.pairwise_iff_getElem.mpr
    intro i j inRangeI inRangeJ _ e sub firstActive nextActive
    obtain ⟨l, lIn, lFace, lLine⟩ := matching sameRows.symm next.rows[i] (List.getElem_mem inRangeI)
    obtain ⟨r, rIn, rFace, rLine⟩ := matching sameRows.symm next.rows[j] (List.getElem_mem inRangeJ)
    have atLeft : (Extent.formula l.guard).holds sub := lFace.symm ▸ firstActive
    have atRight : (Extent.formula r.guard).holds sub := rFace.symm ▸ nextActive
    have active := (checked.extent_exact sub).mpr ⟨l, lIn, atLeft⟩
    change type.family.total.restrict (codes.denote next.rows[i].line) sub.lift =
      type.family.total.restrict (codes.denote next.rows[j].line) sub.lift
    rw [← lLine, ← rLine]
    exact (checked.row_exact sub active l lIn atLeft).symm.trans (checked.row_exact sub active r rIn atRight)

private theorem equalBox {first next : RawBox codes.language target d}
    (old : RawBox.Checked codes.projection first) (new : RawBox.Checked codes.projection next)
    (sameBase : target.denote first.parameter = target.denote next.parameter)
    (sameCap : codes.denote first.cap = codes.denote next.cap)
    (sameRows : rowExtentObservations codes first.rows = rowExtentObservations codes next.rows) :
    old.box = new.box := by
  refine Box.ext_components (old.parameter_exact.trans (sameBase.trans new.parameter_exact.symm))
    ?_ (old.cap_exact.trans (sameCap.trans new.cap_exact.symm)) ?_
  · apply Extent.ext_holds
    intro e sub
    rw [old.extent_exact, new.extent_exact]
    constructor
    · rintro ⟨row, listed, active⟩
      obtain ⟨r, found, face, _⟩ := matching sameRows row listed
      exact ⟨r, found, face.symm ▸ active⟩
    · rintro ⟨row, listed, active⟩
      obtain ⟨r, found, face, _⟩ := matching sameRows.symm row listed
      exact ⟨r, found, face.symm ▸ active⟩
  · intro e sub activeOld activeNew
    obtain ⟨row, listed, active⟩ := (old.extent_exact sub).mp activeOld
    obtain ⟨r, found, face, line⟩ := matching sameRows row listed
    have was := (old.row_exact sub activeOld row listed active)
    have now := (new.row_exact sub activeNew r found (face.symm ▸ active))
    exact was.trans ((congrArg (fun value => type.family.total.restrict value sub.lift) line.symm).trans now.symm)


/-- Equivalent row extents and equal line denotations give identical
certified semantic boxes, even if their written guards differ. -/
theorem Kernel.finish_extent_congr (kernel : Kernel codes) {base newBase : target.Code (d+1)}
    {cap newCap : codes.Field d} {rows newRows : codes.RowFields d}
    (oldValid : RawBox.Valid codes.projection ⟨base, cap.code, rows.rows⟩)
    (sameBase : target.denote newBase = target.denote base)
    (sameCap : codes.denote newCap.code = codes.denote cap.code)
    (sameRows : rowExtentObservations codes newRows.rows = rowExtentObservations codes rows.rows) :
    ∃ newValid : RawBox.Valid codes.projection ⟨newBase, newCap.code, newRows.rows⟩,
      codes.denote (kernel.finish newBase newCap newRows newValid).code =
        codes.denote (kernel.finish base cap rows oldValid).code := by
  let original : RawBox codes.language target d := ⟨base, cap.code, rows.rows⟩
  let replacement : RawBox codes.language target d := ⟨newBase, newCap.code, newRows.rows⟩
  have newValid := preservedBoundary (next := replacement) oldValid sameBase.symm sameCap.symm sameRows.symm
  refine ⟨newValid, ?_⟩
  let old := original.certify codes.projection ((original.check_iff codes.projection).mpr oldValid)
  let new := replacement.certify codes.projection ((replacement.check_iff codes.projection).mpr newValid)
  have boxes : new.box = old.box := equalBox new old sameBase sameCap sameRows
  exact (kernel.finish_value _ _ _ newValid).trans
    ((type.kan.compose_equal boxes _ _).trans (kernel.finish_value _ _ _ oldValid).symm)

/-- A checked composition can be rebuilt from different derivations
of the same base, cap, and written rows. -/
theorem Kernel.finish_congr (kernel : Kernel codes) {base newBase : target.Code (d+1)}
    {cap newCap : codes.Field d} {rows newRows : codes.RowFields d}
    (oldValid : RawBox.Valid codes.projection ⟨base, cap.code, rows.rows⟩)
    (sameBase : target.denote newBase = target.denote base)
    (sameCap : codes.denote newCap.code = codes.denote cap.code)
    (sameRows : rowObservations codes newRows.rows = rowObservations codes rows.rows) :
    ∃ newValid : RawBox.Valid codes.projection ⟨newBase, newCap.code, newRows.rows⟩,
      codes.denote (kernel.finish newBase newCap newRows newValid).code =
        codes.denote (kernel.finish base cap rows oldValid).code :=
  kernel.finish_extent_congr oldValid sameBase sameCap (rowObservations_extent sameRows)

/-- Recheck a single composition using any new operand codes denoting
the restricted old operands. Reification need not preserve literal code
representatives. This rule is shared by recursive term front ends. -/
theorem Kernel.finish_reindex (kernel : Kernel codes)
    (base : target.Code (d+1)) (cap : codes.Field d) (rows : codes.RowFields d)
    (oldValid : RawBox.Valid codes.projection ⟨base, cap.code, rows.rows⟩)
    (sub : CubeSub d e) (newCap : codes.Field e) (newRows : codes.RowFields e)
    (capSame : codes.denote newCap.code = type.family.total.restrict (codes.denote cap.code) sub)
    (rowsSame : rowObservations codes (rows.rows.map (fun row => row.reindex sub)) =
      rowObservations codes newRows.rows) :
    ∃ valid : RawBox.Valid codes.projection ⟨target.rename base sub.lift, newCap.code, newRows.rows⟩,
      codes.denote (kernel.finish (target.rename base sub.lift) newCap newRows valid).code =
        type.family.total.restrict (codes.denote (kernel.finish base cap rows oldValid).code) sub := by
  let raw : RawBox codes.language target d := ⟨base, cap.code, rows.rows⟩
  let newer : RawBox codes.language target e := ⟨target.rename base sub.lift, newCap.code, newRows.rows⟩
  have capDenote : codes.denote (raw.reindex sub).cap = codes.denote newer.cap :=
    (codes.rename_denote cap.code sub).trans capSame.symm
  have newValid := preservedBoundary (next := newer) (oldValid.reindex sub)
    (rfl : target.denote (raw.reindex sub).parameter = target.denote newer.parameter) capDenote (rowObservations_extent rowsSame)
  refine ⟨newValid, ?_⟩
  let original := raw.certify codes.projection ((raw.check_iff codes.projection).mpr oldValid)
  let pulledRaw := (raw.reindex sub).certify codes.projection
    (((raw.reindex sub).check_iff codes.projection).mpr (oldValid.reindex sub))
  let recomputed := newer.certify codes.projection ((newer.check_iff codes.projection).mpr newValid)
  have sameBox : pulledRaw.box = recomputed.box := equalBox pulledRaw recomputed rfl capDenote (rowObservations_extent rowsSame)
  have actual : original.box.pull sub = recomputed.box :=
    (original.reindex_box sub pulledRaw).symm.trans sameBox
  exact (kernel.finish_value _ _ _ newValid).trans
    ((type.kan.compose_equal actual.symm _ _).trans
      ((type.kan.natural original.box original.allowed sub).symm.trans
        (congrArg (fun value => type.family.total.restrict value sub) (kernel.finish_value _ _ _ oldValid).symm)))


mutual

def Term.reindex (sub : CubeSub d e) : Term codes d → Term codes e
  | .given code => .given (codes.rename code sub)
  | .compose base cap sides => .compose (target.rename base sub.lift) (cap.reindex sub) (sides.reindex sub)

def Sides.reindex (sub : CubeSub d e) : Sides codes d → Sides codes e
  | .nil => .nil
  | .cons face line tail => .cons (face.subst sub) (line.reindex sub.lift) (tail.reindex sub)

end

mutual

/-- The local kernel may choose a different code on a pulled box.
Recursive inference still preserves both success and its actual member. -/
theorem Term.infer_reindex (kernel : Kernel codes) :
    (term : Term codes d) → (sub : CubeSub d e) → {field : codes.Field d} →
      term.infer kernel = some field →
      ∃ pulled, (term.reindex sub).infer kernel = some pulled ∧
        codes.denote pulled.code = type.family.total.restrict (codes.denote field.code) sub
  | .given code, sub, _, equation => by
    cases Option.some.inj equation
    exact ⟨_, rfl, codes.rename_denote code sub⟩
  | .compose base cap sides, sub, field, equation => by
    cases capEq : cap.infer kernel with
    | none => simp [Term.infer, capEq] at equation
    | some capField =>
      cases sidesEq : sides.infer kernel with
      | none => simp [Term.infer, capEq, sidesEq] at equation
      | some rowFields =>
        let raw : RawBox codes.language target _ := ⟨base, capField.code, rowFields.rows⟩
        by_cases accepted : raw.check codes.projection = true
        · have valid := (raw.check_iff codes.projection).mp accepted
          have computed : some (kernel.finish base capField rowFields valid) = some field := by
            simpa [Term.infer, capEq, sidesEq, raw, accepted] using equation
          cases Option.some.inj computed
          obtain ⟨newCap, computedCap, capSame⟩ :=
            Term.infer_reindex kernel cap sub capEq
          obtain ⟨newRows, computedRows, rowsSame⟩ :=
            Sides.infer_reindex kernel sides sub sidesEq
          obtain ⟨newValid, output⟩ :=
            kernel.finish_reindex base capField rowFields valid sub newCap newRows capSame rowsSame
          have newAccepted := (RawBox.check_iff codes.projection _).mpr newValid
          exact ⟨kernel.finish (target.rename base sub.lift) newCap newRows newValid,
            by simp [Term.reindex, Term.infer, computedCap, computedRows, newAccepted], output⟩
        · simp [Term.infer, capEq, sidesEq, raw, accepted] at equation

theorem Sides.infer_reindex (kernel : Kernel codes) :
    (sides : Sides codes d) → (sub : CubeSub d e) → {fields : codes.RowFields d} →
      sides.infer kernel = some fields →
        ∃ pulled, (sides.reindex sub).infer kernel = some pulled ∧
          rowObservations codes (fields.rows.map (fun row => row.reindex sub)) = rowObservations codes pulled.rows
  | .nil, _, _, equation => by
    cases Option.some.inj equation
    exact ⟨_, rfl, rfl⟩
  | .cons face term tail, sub, field, equation => by
    cases head : term.infer kernel with
    | none => simp [Sides.infer, head] at equation
    | some line =>
      cases rest : tail.infer kernel with
      | none => simp [Sides.infer, head, rest] at equation
      | some rowFields =>
        have computed : some (rowFields.cons face line) = some field := by
          simpa [Sides.infer, head, rest] using equation
        cases Option.some.inj computed
        obtain ⟨newLine, computedLine, sameLine⟩ := Term.infer_reindex kernel term sub.lift head
        obtain ⟨newRows, computedRows, sameRows⟩ := Sides.infer_reindex kernel tail sub rest
        refine ⟨newRows.cons (face.subst sub) newLine, ?_, ?_⟩
        · simp [Sides.reindex, Sides.infer, computedLine, computedRows]
        · change (face.subst sub, codes.denote (codes.rename line.code sub.lift)) ::
            rowObservations codes (rowFields.rows.map (fun row => row.reindex sub)) =
            (face.subst sub, codes.denote newLine.code) :: rowObservations codes newRows.rows
          rw [sameRows, codes.rename_denote, sameLine]

end

/-- Checked recursive terms can be used directly as formed judgements,
with all recursive operands retained in the scheduled graph. -/
def compileField (formation : FormationCompiler.Derivation target.family type) (field : codes.Field d) :
    ReadyCuts.Rooted (JudgementResult (target.denote (codes.encode field.code)) (codes.denote field.code)) :=
  JudgementCompiler.compileJudgement formation field.derive (codes.sound field.code).symm

theorem compileField_terminal (formation : FormationCompiler.Derivation target.family type)
    (field : codes.Field d) {state : ReadyCuts.State (compileField formation field).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (compileField formation field).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compileField formation field
    (state.values graph.root).map (cast graph.resultType) =
      some ⟨type, codes.denote field.code, (codes.sound field.code).symm, rfl, HEq.rfl⟩ :=
  JudgementCompiler.judgement_terminal formation field.derive (codes.sound field.code).symm reaches terminal

namespace Example

open AnnotatedJudgementCheck (NatCode natLanguage natOver terminalLanguage)
open PresheafNat (fibrantNat)

private def natCodes : Codes terminalLanguage fibrantNat where
  Code _ := NatCode
  denote := natLanguage.denote
  rename := natLanguage.rename
  rename_denote := natLanguage.rename_denote
  equal := natLanguage.equal
  equal_iff := natLanguage.equal_iff
  encode := natOver.encode
  sound := natOver.sound

private def natKernel : Kernel natCodes where
  result raw _ := raw.cap
  result_exact _ _ := rfl

private def leaf (value : Nat) : Term natCodes d := .given (.numeral value)

private def inner (cap side : Nat) : Term natCodes (d+1) :=
  .compose () (leaf cap) (.cons (.literal 0 false) (leaf side) .nil)

private def nested (side : Nat) : Term natCodes 1 :=
  .compose () (inner 7 7) (.cons (.literal 0 true) (inner 7 side) .nil)

#guard (nested 7).infer natKernel |>.isSome
#guard !((nested 8).infer natKernel |>.isSome)
#guard (match (nested 7).infer natKernel with
  | some field => field.code.read == 7 && field.derive.compile.program.count > 5
  | none => false)

end Example
end NatCubical.Glue.Sections.RecursiveKanJudgements
