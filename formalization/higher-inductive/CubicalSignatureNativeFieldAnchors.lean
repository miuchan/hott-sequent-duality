import CubicalSignatureNativeAlgebraFieldMaps
import CubicalSignatureAlgebraMapCubes

namespace NatCubical.Glue.Sections.SignatureNativeFieldAnchors

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeName)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureAlgebraMapCubes (At atZero constant_atZero atZero_constant constant)

universe u

noncomputable section

variable {X Y : Context.{u}} {first next : Scope.{u}}
  {parameter : Map X first.total} {targetParameter : Map Y next.total} {change : Map X Y}

/-- The original two lexical lookups and their evaluated universe names at the chosen models. -/
structure Names (parameter : Map X first.total) (targetParameter : Map Y next.total) (index : Nat) where
  first : CodeEntry first index
  next : CodeEntry next index
  sourceCode : Map X russellUniverse.{u}
  targetCode : Map Y russellUniverse.{u}
  firstNamed : parameter.thenMap first.code.name = sourceCode
  nextNamed : targetParameter.thenMap next.code.name = targetCode

namespace Names

private theorem weakened_name {scope : Scope.{u}} {P : Context.{u}} {site : Map P scope.total}
    {index : Nat} {codeMap : Map P russellUniverse.{u}} {form : TypeForm scope.total}
    (graph : Graph form site) (entry : CodeEntry scope index) (named : site.thenMap entry.code.name = codeMap) :
    graph.lift.thenMap (entry.weaken form).code.name = codeMap := by
  rw [entry.weaken_name]
  exact (congrArg (fun map => map.thenMap entry.code.name) graph.lift_over).trans named

def weaken {index : Nat} (names : Names parameter targetParameter index)
    {before : TypeForm first.total} {after : TypeForm next.total}
    (source : Graph before parameter) (target : Graph after targetParameter) :
    Names (first := first.bind before) (next := next.bind after) source.lift target.lift (index+1) :=
  ⟨names.first.weaken before, names.next.weaken after, names.sourceCode, names.targetCode,
    weakened_name source names.first names.firstNamed, weakened_name target names.next names.nextNamed⟩

def fresh (source : Graph (TypeForm.universeType (Γ := first.total)) parameter)
    (target : Graph (TypeForm.universeType (Γ := next.total)) targetParameter) :
    Names (first := first.bind .universeType) (next := next.bind .universeType) source.lift target.lift 0 :=
  ⟨CodeEntry.fresh first, CodeEntry.fresh next, universeName source, universeName target,
    CodeEntry.fresh_name source, CodeEntry.fresh_name target⟩

def ofVertex {index : Nat} (anchor : SignatureNativeAlgebraFieldMaps.Anchor parameter targetParameter change index) :
    Names parameter targetParameter index :=
  ⟨anchor.first, anchor.next, anchor.sourceCode, anchor.targetCode, anchor.firstNamed, anchor.nextNamed⟩

end Names

/-- A universe anchor stores a genuine family-map cube, varying over the entire exterior cube. -/
structure Anchor (parameter : Map X first.total) (targetParameter : Map Y next.total)
    (change : Map X Y) (rank index : Nat) where
  names : Names parameter targetParameter index
  fibres : At (source := ⟨X, names.sourceCode⟩) (target := ⟨Y, names.targetCode⟩) change rank

namespace Anchor

variable {rank index : Nat} (anchor : Anchor parameter targetParameter change rank index)

def restrict {degree : Nat} (sub : CubeSub rank degree) : Anchor parameter targetParameter change degree index :=
  ⟨anchor.names, SignatureAlgebraMapCubes.restrict anchor.fibres sub⟩

theorem ext {a b : Anchor parameter targetParameter change rank index}
    (same : a.names = b.names) (fibres : HEq a.fibres b.fibres) : a = b := by
  cases a
  cases b
  cases same
  cases fibres
  rfl

theorem restrict_id : anchor.restrict CubeSub.identity = anchor :=
  ext rfl (heq_of_eq (SignatureAlgebraMapCubes.restrict_id anchor.fibres))

theorem restrict_compose {degree width : Nat} (one : CubeSub rank degree) (two : CubeSub degree width) :
    (anchor.restrict one).restrict two = anchor.restrict (one.thenDo two) :=
  ext rfl (heq_of_eq (SignatureAlgebraMapCubes.restrict_compose anchor.fibres one two))

theorem restrict_congruent {degree : Nat} {one two : CubeSub rank degree} (same : CubeEquivalent one two) :
    anchor.restrict one = anchor.restrict two :=
  ext rfl (heq_of_eq (SignatureAlgebraMapCubes.restrict_congruent anchor.fibres same))

def weaken {before : TypeForm first.total} {after : TypeForm next.total}
    (source : Graph before parameter) (target : Graph after targetParameter) :
    Anchor (first := first.bind before) (next := next.bind after) source.lift target.lift change rank (index+1) :=
  ⟨anchor.names.weaken source target, anchor.fibres⟩

def fresh (source : Graph (TypeForm.universeType (Γ := first.total)) parameter)
    (target : Graph (TypeForm.universeType (Γ := next.total)) targetParameter)
    (fibres : At (source := ⟨X, universeName source⟩) (target := ⟨Y, universeName target⟩) change rank) :
    Anchor (first := first.bind .universeType) (next := next.bind .universeType) source.lift target.lift change rank 0 :=
  ⟨Names.fresh source target, fibres⟩

def vertex (anchor : Anchor parameter targetParameter change 0 index) :
    SignatureNativeAlgebraFieldMaps.Anchor parameter targetParameter change index :=
  ⟨anchor.names.first, anchor.names.next, anchor.names.sourceCode, anchor.names.targetCode,
    anchor.names.firstNamed, anchor.names.nextNamed, atZero anchor.fibres⟩

def ofFixed (rank : Nat) (anchor : SignatureNativeAlgebraFieldMaps.Anchor parameter targetParameter change index) :
    Anchor parameter targetParameter change rank index := ⟨Names.ofVertex anchor, constant anchor.fibres⟩

abbrev ofVertex (anchor : SignatureNativeAlgebraFieldMaps.Anchor parameter targetParameter change index) :
    Anchor parameter targetParameter change 0 index := ofFixed 0 anchor

theorem vertex_ofVertex (anchor : SignatureNativeAlgebraFieldMaps.Anchor parameter targetParameter change index) :
    (ofVertex anchor).vertex = anchor := by
  cases anchor
  simp only [ofVertex, ofFixed, vertex, Names.ofVertex, atZero_constant]

theorem ofVertex_vertex (anchor : Anchor parameter targetParameter change 0 index) :
    ofVertex anchor.vertex = anchor := by
  cases anchor with
  | mk names fibres =>
    cases names
    simp only [ofVertex, ofFixed, vertex, Names.ofVertex, constant_atZero]

section Read

variable {oldSource newSource : Map X russellUniverse.{u}} {oldTarget newTarget : Map Y russellUniverse.{u}}

private def retag (left : oldSource = newSource) (right : oldTarget = newTarget)
    (cube : At (source := ⟨X, oldSource⟩) (target := ⟨Y, oldTarget⟩) change rank) :
    At (source := ⟨X, newSource⟩) (target := ⟨Y, newTarget⟩) change rank :=
  left ▸ right ▸ cube

private theorem retag_restrict (left : oldSource = newSource) (right : oldTarget = newTarget)
    (cube : At (source := ⟨X, oldSource⟩) (target := ⟨Y, oldTarget⟩) change rank)
    {degree : Nat} (sub : CubeSub rank degree) :
    SignatureAlgebraMapCubes.restrict (retag left right cube) sub =
      retag left right (SignatureAlgebraMapCubes.restrict cube sub) := by
  cases left
  cases right
  rfl

private theorem retag_atZero (left : oldSource = newSource) (right : oldTarget = newTarget)
    (cube : At (source := ⟨X, oldSource⟩) (target := ⟨Y, oldTarget⟩) change 0) :
    atZero (retag left right cube) =
      cast (congrArg (fun code => UniverseField.MapOver ⟨X, code⟩ ⟨Y, newTarget⟩ change) left)
        (cast (congrArg (fun code => UniverseField.MapOver ⟨X, oldSource⟩ ⟨Y, code⟩ change) right) (atZero cube)) := by
  cases left
  cases right
  rfl

variable {sourceCode : Term first.total russellUniverse.{u}} {targetCode : Term next.total russellUniverse.{u}}
  (firstCode : sourceCode = anchor.names.first.code) (nextCode : targetCode = anchor.names.next.code)

include firstCode in
private theorem currentSource : anchor.names.sourceCode = parameter.thenMap sourceCode.name :=
  ((congrArg (fun term => parameter.thenMap term.name) firstCode).trans anchor.names.firstNamed).symm

include nextCode in
private theorem currentTarget : anchor.names.targetCode = targetParameter.thenMap targetCode.name :=
  ((congrArg (fun term => targetParameter.thenMap term.name) nextCode).trans anchor.names.nextNamed).symm

def atCodes : At (source := ⟨X, parameter.thenMap sourceCode.name⟩)
    (target := ⟨Y, targetParameter.thenMap targetCode.name⟩) change rank :=
  retag (currentSource anchor firstCode) (currentTarget anchor nextCode) anchor.fibres

theorem atCodes_restrict {degree : Nat} (sub : CubeSub rank degree) :
    SignatureAlgebraMapCubes.restrict (anchor.atCodes firstCode nextCode) sub =
      (anchor.restrict sub).atCodes firstCode nextCode :=
  retag_restrict _ _ anchor.fibres sub

theorem atCodes_vertex (anchor : Anchor parameter targetParameter change 0 index)
    (firstCode : sourceCode = anchor.names.first.code) (nextCode : targetCode = anchor.names.next.code) :
    atZero (anchor.atCodes firstCode nextCode) = anchor.vertex.atCodes firstCode nextCode :=
  retag_atZero _ _ anchor.fibres

end Read

def interpretation : (a : Map X russellUniverse.{u}) × (b : Map Y russellUniverse.{u}) ×
    At (source := ⟨X, a⟩) (target := ⟨Y, b⟩) change rank :=
  ⟨anchor.names.sourceCode, anchor.names.targetCode, anchor.fibres⟩

end Anchor

abbrev Environment (parameter : Map X first.total) (targetParameter : Map Y next.total)
    (change : Map X Y) (rank : Nat) :=
  ∀ index, Option (Anchor parameter targetParameter change rank index)

namespace Environment

variable {rank : Nat} (environment : Environment parameter targetParameter change rank)

def restrict {degree : Nat} (sub : CubeSub rank degree) : Environment parameter targetParameter change degree :=
  fun index => (environment index).map (fun anchor => anchor.restrict sub)

theorem restrict_at {index degree : Nat} {anchor : Anchor parameter targetParameter change rank index}
    (found : environment index = some anchor) (sub : CubeSub rank degree) :
    environment.restrict sub index = some (anchor.restrict sub) := by
  change (environment index).map _ = _
  rw [found]
  rfl

theorem restrict_id : environment.restrict CubeSub.identity = environment := by
  funext index
  unfold restrict
  cases environment index with
  | none => rfl
  | some anchor => exact congrArg some anchor.restrict_id

theorem restrict_compose {a b : Nat} (one : CubeSub rank a) (two : CubeSub a b) :
    (environment.restrict one).restrict two = environment.restrict (one.thenDo two) := by
  funext index
  unfold restrict
  cases environment index with
  | none => rfl
  | some anchor => exact congrArg some (anchor.restrict_compose one two)

theorem restrict_congruent {degree : Nat} {one two : CubeSub rank degree} (same : CubeEquivalent one two) :
    environment.restrict one = environment.restrict two := by
  funext index
  unfold restrict
  cases environment index with
  | none => rfl
  | some anchor => exact congrArg some (anchor.restrict_congruent same)

def ofFixed (rank : Nat) (chosen : SignatureNativeAlgebraFieldMaps.Environment parameter targetParameter change) :
    Environment parameter targetParameter change rank :=
  fun index => (chosen index).map (Anchor.ofFixed rank)

theorem ofFixed_restrict (chosen : SignatureNativeAlgebraFieldMaps.Environment parameter targetParameter change)
    {rank degree : Nat} (sub : CubeSub rank degree) : (ofFixed rank chosen).restrict sub = ofFixed degree chosen := by
  funext index
  unfold restrict ofFixed
  cases chosen index <;> rfl

variable {before : TypeForm first.total} {after : TypeForm next.total}
  (source : Graph before parameter) (target : Graph after targetParameter)

def extend (new : Option (Anchor (first := first.bind before) (next := next.bind after) source.lift target.lift change rank 0)) :
    Environment (first := first.bind before) (next := next.bind after) source.lift target.lift change rank
  | 0 => new
  | index+1 => (environment index).map (fun anchor => anchor.weaken source target)

theorem restrict_extend
    (new : Option (Anchor (first := first.bind before) (next := next.bind after) source.lift target.lift change rank 0))
    {degree : Nat} (sub : CubeSub rank degree) :
    (environment.extend source target new).restrict sub =
      (environment.restrict sub).extend source target (new.map (fun anchor => anchor.restrict sub)) := by
  funext index
  cases index with
  | zero => rfl
  | succ index =>
    change ((environment index).map (fun anchor => anchor.weaken source target)).map _ =
      ((environment index).map (fun anchor => anchor.restrict sub)).map _
    cases environment index <;> rfl

theorem extend_previous
    (new : Option (Anchor (first := first.bind before) (next := next.bind after) source.lift target.lift change rank 0))
    {index : Nat} (anchor : Anchor parameter targetParameter change rank index) (found : environment index = some anchor) :
    environment.extend source target new (index+1) = some (anchor.weaken source target) := by
  change (environment index).map _ = _
  rw [found]
  rfl

end Environment

end
end NatCubical.Glue.Sections.SignatureNativeFieldAnchors
