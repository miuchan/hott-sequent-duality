import CubicalSignatureNativeFieldCubes

namespace NatCubical.Glue.Sections.SignatureNativeFieldAnchors

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureAlgebraMapCubes (At)

universe u

noncomputable section

variable {X Y Z : Context.{u}} {first middle last : Scope.{u}} {rank index : Nat}
  {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total}
  {f : Map X Y} {g : Map Y Z}

private theorem entry_eq (host : Host.{u}) {scope : Scope.{u}} {index : Nat} (one two : CodeEntry scope index) : one = two := by
  have value := Option.some.inj (one.lookup.symm.trans two.lookup)
  have code := Option.some.inj ((one.read host).symm.trans (two.read host))
  cases one
  cases two
  cases value
  cases code
  rfl

namespace Names

def thenMap (one : Names p q index) (two : Names q r index) : Names p r index :=
  ⟨one.first, two.next, one.sourceCode, two.targetCode, one.firstNamed, two.nextNamed⟩

theorem middleEntry (one : Names p q index) (two : Names q r index) (host : Host.{u}) : one.next = two.first :=
  entry_eq host one.next two.first

theorem middleCode (one : Names p q index) (two : Names q r index) (host : Host.{u}) : one.targetCode = two.sourceCode :=
  one.nextNamed.symm.trans ((congrArg (fun entry : CodeEntry middle index => q.thenMap entry.code.name)
    (one.middleEntry two host)).trans two.firstNamed)

end Names

section Transport

variable {s s' : Map X russellUniverse.{u}} {m m' m'' : Map Y russellUniverse.{u}} {t t' : Map Z russellUniverse.{u}}

private def carry {P Q : Context.{u}} {a a' : Map P russellUniverse.{u}} {b b' : Map Q russellUniverse.{u}} {move : Map P Q}
    (left : a = a') (right : b = b') (cube : At (source := ⟨P, a⟩) (target := ⟨Q, b⟩) move rank) :
    At (source := ⟨P, a'⟩) (target := ⟨Q, b'⟩) move rank :=
  left ▸ right ▸ cube

private theorem carry_thenMap (incoming : At (source := ⟨X, s⟩) (target := ⟨Y, m⟩) f rank)
    (outgoing : At (source := ⟨Y, m'⟩) (target := ⟨Z, t⟩) g rank)
    (same : m' = m) (left : s = s') (right : t = t') (middle₁ : m = m'') (middle₂ : m' = m'') :
    carry left right (SignatureAlgebraMapCubes.thenMap incoming (carry same rfl outgoing)) =
      SignatureAlgebraMapCubes.thenMap (carry left middle₁ incoming) (carry middle₂ right outgoing) := by
  cases same
  cases left
  cases right
  cases middle₁
  rfl

private theorem carry_restrict {degree : Nat} (left : s = s') (right : m = m')
    (cube : At (source := ⟨X, s⟩) (target := ⟨Y, m⟩) f rank) (sub : CubeSub rank degree) :
    SignatureAlgebraMapCubes.restrict (carry left right cube) sub =
      carry left right (SignatureAlgebraMapCubes.restrict cube sub) := by
  cases left
  cases right
  rfl

end Transport

namespace Anchor

variable (incoming : Anchor p q f rank index) (outgoing : Anchor q r g rank index)

theorem middleEntry (host : Host.{u}) : incoming.names.next = outgoing.names.first :=
  incoming.names.middleEntry outgoing.names host

/-- At a shared model a literal equality of the evaluated middle code
    suffices to compose the whole two cube maps. -/
def thenMapOfNamed (same : outgoing.names.sourceCode = incoming.names.targetCode) :
    Anchor p r (f.thenMap g) rank index :=
  ⟨incoming.names.thenMap outgoing.names,
    SignatureAlgebraMapCubes.thenMap incoming.fibres (carry same rfl outgoing.fibres)⟩

/-- Compose at the shared instance of the native model and its actual
    lexical lookup. The original outer lexical entries remain visible. -/
def thenMap (host : Host.{u}) : Anchor p r (f.thenMap g) rank index :=
  thenMapOfNamed incoming outgoing (incoming.names.middleCode outgoing.names host).symm

theorem thenMap_restrict (host : Host.{u}) {degree : Nat} (sub : CubeSub rank degree) :
    (incoming.thenMap outgoing host).restrict sub = (incoming.restrict sub).thenMap (outgoing.restrict sub) host := by
  apply Anchor.ext
  · rfl
  · apply heq_of_eq
    exact (SignatureAlgebraMapCubes.thenMap_restrict _ _ sub).trans
      (congrArg (SignatureAlgebraMapCubes.thenMap (SignatureAlgebraMapCubes.restrict incoming.fibres sub))
        (carry_restrict _ _ outgoing.fibres sub))

theorem thenMap_weaken (host : Host.{u}) {l : TypeForm first.total} {m : TypeForm middle.total} {n : TypeForm last.total}
    (source : Graph l p) (shared : Graph m q) (target : Graph n r) :
    (incoming.thenMap outgoing host).weaken source target =
      (incoming.weaken source shared).thenMap (outgoing.weaken shared target) host :=
  rfl

theorem atCodes_thenMapOfNamed (same : outgoing.names.sourceCode = incoming.names.targetCode)
    {a : Term first.total russellUniverse.{u}} {b : Term middle.total russellUniverse.{u}} {c : Term last.total russellUniverse.{u}}
    (source : a = incoming.names.first.code) (firstMiddle : b = incoming.names.next.code)
    (nextMiddle : b = outgoing.names.first.code) (target : c = outgoing.names.next.code) :
    (incoming.thenMapOfNamed outgoing same).atCodes source target =
      SignatureAlgebraMapCubes.thenMap (incoming.atCodes source firstMiddle) (outgoing.atCodes nextMiddle target) :=
  carry_thenMap incoming.fibres outgoing.fibres same _ _ _ _

theorem atCodes_thenMap (host : Host.{u})
    {a : Term first.total russellUniverse.{u}} {b : Term middle.total russellUniverse.{u}} {c : Term last.total russellUniverse.{u}}
    (source : a = incoming.names.first.code) (firstMiddle : b = incoming.names.next.code)
    (nextMiddle : b = outgoing.names.first.code) (target : c = outgoing.names.next.code) :
    (incoming.thenMap outgoing host).atCodes source target =
      SignatureAlgebraMapCubes.thenMap (incoming.atCodes source firstMiddle) (outgoing.atCodes nextMiddle target) :=
  incoming.atCodes_thenMapOfNamed outgoing _ source firstMiddle nextMiddle target

theorem fresh_thenMap (host : Host.{u}) (source : Graph .universeType p) (shared : Graph .universeType q)
    (target : Graph .universeType r)
    (a : At (source := ⟨X, SignatureKaposiKovacsLargeGuardedFields.universeName source⟩)
      (target := ⟨Y, SignatureKaposiKovacsLargeGuardedFields.universeName shared⟩) f rank)
    (b : At (source := ⟨Y, SignatureKaposiKovacsLargeGuardedFields.universeName shared⟩)
      (target := ⟨Z, SignatureKaposiKovacsLargeGuardedFields.universeName target⟩) g rank) :
    (Anchor.fresh source shared a).thenMap (Anchor.fresh shared target b) host =
      Anchor.fresh source target (SignatureAlgebraMapCubes.thenMap a b) :=
  rfl

/-- The identity cube of an exact retained universe entry. -/
def identity {code : Map X russellUniverse.{u}} (entry : CodeEntry first index)
    (named : p.thenMap entry.code.name = code) (rank : Nat) : Anchor p p (Map.identityMap X) rank index :=
  ⟨⟨entry, entry, code, code, named, named⟩, SignatureAlgebraMapCubes.constant (FamilyMap.identityFamily _)⟩

theorem identity_thenMap (host : Host.{u}) :
    (identity incoming.names.first incoming.names.firstNamed rank).thenMap incoming host = incoming := by
  apply Anchor.ext
  · rfl
  · apply heq_of_eq
    exact FamilyMap.equal_of_value_eq fun _ => rfl

theorem thenMap_identity (host : Host.{u}) :
    incoming.thenMap (identity incoming.names.next incoming.names.nextNamed rank) host = incoming := by
  apply Anchor.ext
  · rfl
  · apply heq_of_eq
    exact FamilyMap.equal_of_value_eq fun _ => rfl

section Associativity

variable {W : Context.{u}} {final : Scope.{u}} {site : Map W final.total} {h : Map Z W}

private theorem composeCubes_assoc
    {a : Map X russellUniverse.{u}} {b b' : Map Y russellUniverse.{u}}
    {c c' : Map Z russellUniverse.{u}} {d : Map W russellUniverse.{u}}
    (one : At (source := ⟨X, a⟩) (target := ⟨Y, b⟩) f rank)
    (two : At (source := ⟨Y, b'⟩) (target := ⟨Z, c⟩) g rank)
    (three : At (source := ⟨Z, c'⟩) (target := ⟨W, d⟩) h rank)
    (joined : b' = b) (following : c' = c) :
    SignatureAlgebraMapCubes.thenMap (SignatureAlgebraMapCubes.thenMap one (carry joined rfl two))
        (carry following rfl three) =
      SignatureAlgebraMapCubes.thenMap one
        (carry joined rfl (SignatureAlgebraMapCubes.thenMap two (carry following rfl three))) := by
  cases joined
  cases following
  exact FamilyMap.equal_of_value_eq fun _ => rfl

theorem thenMap_assoc (finalMap : Anchor r site h rank index) (middleHost lastHost : Host.{u}) :
    (incoming.thenMap outgoing middleHost).thenMap finalMap lastHost =
      incoming.thenMap (outgoing.thenMap finalMap lastHost) middleHost := by
  apply Anchor.ext
  · rfl
  · apply heq_of_eq
    exact composeCubes_assoc incoming.fibres outgoing.fibres finalMap.fibres _ _

end Associativity

end Anchor

namespace Environment

variable (incoming : Environment p q f rank) (outgoing : Environment q r g rank) (host : Host.{u})

/-- Both sides must retain the same ordinal for it to have a composite anchor. -/
def thenMap : Environment p r (f.thenMap g) rank := fun index =>
  (incoming index).bind (fun a => (outgoing index).map (fun b => a.thenMap b host))

theorem thenMap_at {a : Anchor p q f rank index} {b : Anchor q r g rank index}
    (firstFound : incoming index = some a) (nextFound : outgoing index = some b) :
    incoming.thenMap outgoing host index = some (a.thenMap b host) := by
  simp only [thenMap, firstFound, nextFound, Option.bind_some, Option.map_some]

theorem thenMap_some_iff (joined : Anchor p r (f.thenMap g) rank index) :
    incoming.thenMap outgoing host index = some joined ↔
      ∃ a b, incoming index = some a ∧ outgoing index = some b ∧ a.thenMap b host = joined := by
  simp only [thenMap, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, b, hb, agreement⟩
    exact ⟨a, b, ha, hb, agreement⟩
  · rintro ⟨a, b, ha, hb, agreement⟩
    exact ⟨a, ha, b, hb, agreement⟩

theorem thenMap_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (incoming.thenMap outgoing host).restrict sub = (incoming.restrict sub).thenMap (outgoing.restrict sub) host := by
  funext index
  simp only [thenMap, restrict]
  cases incoming index with
  | none => rfl
  | some a =>
    cases outgoing index with
    | none => rfl
    | some b => exact congrArg some (a.thenMap_restrict b host sub)

theorem thenMap_extend {l : TypeForm first.total} {m : TypeForm middle.total} {n : TypeForm last.total}
    (source : Graph l p) (shared : Graph m q) (target : Graph n r)
    (a : Option (Anchor (first := first.bind l) (next := middle.bind m) source.lift shared.lift f rank 0))
    (b : Option (Anchor (first := middle.bind m) (next := last.bind n) shared.lift target.lift g rank 0)) :
    (incoming.extend source shared a).thenMap (outgoing.extend shared target b) host =
      (incoming.thenMap outgoing host).extend source target (a.bind (fun initial => b.map (fun final => initial.thenMap final host))) := by
  funext index
  cases index with
  | zero => rfl
  | succ index =>
    simp only [thenMap, extend]
    cases incoming index <;> cases outgoing index <;> rfl

theorem thenMap_assoc {W : Context.{u}} {final : Scope.{u}} {site : Map W final.total} {h : Map Z W}
    (finalMap : Environment r site h rank) (lastHost : Host.{u}) :
    (incoming.thenMap outgoing host).thenMap finalMap lastHost =
      incoming.thenMap (outgoing.thenMap finalMap lastHost) host := by
  funext index
  simp only [thenMap]
  cases incoming index with
  | none => rfl
  | some a =>
    cases outgoing index with
    | none => rfl
    | some b =>
      cases finalMap index with
      | none => rfl
      | some c => exact congrArg some (a.thenMap_assoc b c host lastHost)

end Environment

end
end NatCubical.Glue.Sections.SignatureNativeFieldAnchors

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeFieldAnchors (Anchor)

universe u

theorem readMap_thenMap {X Y Z : Context.{u}} {first middle last : Scope.{u}} {rank index : Nat}
    {p : Map X first.total} {q : Map Y middle.total} {r : Map Z last.total} {f : Map X Y} {g : Map Y Z}
    (incoming : Anchor p q f rank index) (outgoing : Anchor q r g rank index) {sourceHost lastHost : Host.{u}} (middleHost : Host.{u})
    {a : Term first.total russellUniverse.{u}} {b : Term middle.total russellUniverse.{u}} {c : Term last.total russellUniverse.{u}}
    (source : RawTerm.code sourceHost first (.variable index) = some a)
    (shared : RawTerm.code middleHost middle (.variable index) = some b)
    (target : RawTerm.code lastHost last (.variable index) = some c) :
    readMap (incoming.thenMap outgoing middleHost) source target =
      SignatureAlgebraMapCubes.thenMap (readMap incoming source shared) (readMap outgoing shared target) :=
  incoming.atCodes_thenMap outgoing middleHost
    (Option.some.inj (source.symm.trans (incoming.names.first.read sourceHost)))
    (Option.some.inj (shared.symm.trans (incoming.names.next.read middleHost)))
    (Option.some.inj (shared.symm.trans (outgoing.names.first.read middleHost)))
    (Option.some.inj (target.symm.trans (outgoing.names.next.read lastHost)))

end NatCubical.Glue.Sections.SignatureNativeFieldCubes
