import CubicalSignatureKaposiKovacsDisplayedDecodedSpineCore
import CubicalSignatureKaposiKovacsDisplayedInfinitaryCodes

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedBetaReading

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading CoreRead)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness abstractWitness_apply)
open SignatureLargeApplication (decodedArgument)
open BoundSides (CubeSub)

universe u v

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {E : Context.{u}}
  (native : CoreRead host scope source) (erase : Map E scope.total)

abbrev nativeCode := erase.thenMap native.code

abbrev decoded := Russell.decodeFibrant (nativeCode native erase)

def localMember : MemberAt (nativeCode native erase) :=
  SignatureLexical.member erase native.code (erase.thenMap native.member.term.name)
    (fun point => native.member.atParameter (erase.apply point))

/-- The generic line is indexed by the complete native beta type, so
its displayed predicate varies with the native proof. The known
whole computation is selected at the actual native core member. -/
structure Frame where
  site : Presheaf.{v}
  motive : Fibrant.{v,u} site
  line : PathLine (decoded native erase).family.total motive.family.projection
  path : Map E line.displayed.total
  overProof : path.thenMap line.displayed.projection = (localMember native erase).term.name

namespace Frame

variable {native erase} (verified : Frame.{u,v} native erase)

abbrev compact := SmallDisplayedPaths.fibrant verified.motive verified.line

def witness : CodeWitness (nativeCode native erase) :=
  abstractWitness (nativeCode native erase) verified.compact.classify

def domain : Domain (D := (decoded native erase).family.total) native.type erase :=
  ⟨(decoded native erase).family.projection, (SignatureLexical.decodedMap erase native.code).value,
    Map.equal_of_apply_eq fun point => (SignatureLexical.decodedMap erase native.code).over point, verified.witness⟩

private theorem decoded_universal {X Y : Context.{u}} (change : Map Y X) (code : Map X russellUniverse.{u}) :
    (SignatureLexical.decodedMap change code).value.thenMap (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d member
  have agree : (Russell.decodeFibrant code).family.reindex change =
      (Russell.decodeFibrant (change.thenMap code)).family :=
    congrArg Fibrant.family ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change)
  exact Sigma.ext (congrArg code.apply ((SignatureLexical.decodedMap change code).over member))
    ((Russell.decodeFibrant code).family.realizedMap_value change agree member)

private theorem apply_congr {X Y : Context.{u}} {code : Map X russellUniverse.{u}}
    (witness : CodeWitness code) (parameter : Map Y X) {first next : Map Y Russell.decoded.{u}.total}
    (same : first = next) (firstAt : first.thenMap Russell.decoded.projection = parameter.thenMap code)
    (nextAt : next.thenMap Russell.decoded.projection = parameter.thenMap code) :
    witness.apply parameter first firstAt = witness.apply parameter next nextAt := by
  cases same
  rfl

/-- The selected Russell code is the classification of the compact
whole path family, with its transferred chosen Kan structure. -/
theorem code_classifies : verified.domain.codeAt = verified.compact.classify := by
  let code := nativeCode native erase
  let restricted := decoded native erase
  have atMember : (Map.identityMap restricted.family.total).thenMap restricted.family.projection = restricted.family.projection := rfl
  have evaluated := abstractWitness_apply code verified.compact.classify restricted.family.projection
    (Map.identityMap restricted.family.total) atMember
  exact (apply_congr verified.witness restricted.family.projection (decoded_universal erase native.code)
    verified.domain.universal_over (congrArg (fun name => name.thenMap code) atMember)).trans evaluated

theorem domain_shape : Russell.decodeFibrant verified.domain.codeAt = verified.compact :=
  (congrArg Russell.decodeFibrant verified.code_classifies).trans (Russell.decodeFibrant_classify _)

private def castTotal {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B) :
    Map A.family.total B.family.total :=
  same ▸ Map.identityMap _

private theorem cast_projects {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B) :
    (castTotal same).thenMap B.family.projection = A.family.projection := by
  cases same
  rfl

private theorem cast_inverse {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B) :
    (castTotal same.symm).thenMap (castTotal same) = Map.identityMap B.family.total := by
  cases same
  rfl

def compactPath : Map E verified.compact.family.total :=
  verified.path.thenMap (SmallDisplayedPaths.decodeMap verified.motive verified.line)

theorem compact_projects : verified.compactPath.thenMap verified.compact.family.projection =
    (localMember native erase).term.name :=
  verified.overProof

def shown : Map E verified.domain.family.total :=
  verified.compactPath.thenMap (castTotal verified.domain_shape.symm)

theorem shown_projects : verified.shown.thenMap verified.domain.family.projection =
    (localMember native erase).term.name :=
  (congrArg verified.compactPath.thenMap (cast_projects verified.domain_shape.symm)).trans verified.compact_projects

private theorem decoded_identity {X : Context.{u}} (code : Map X russellUniverse.{u}) :
    (SignatureLexical.decodedMap (Map.identityMap X) code).value =
      Map.identityMap (Russell.decodeFibrant code).family.total := by
  apply Map.equal_of_apply_eq
  intro d point
  let family := (Russell.decodeFibrant code).family
  let map := SignatureLexical.decodedMap (Map.identityMap X) code
  exact Sigma.ext (map.over point) (family.realizedMap_value (Map.identityMap X) family.reindex_identity point)

/-- Expose the verified native beta proof as a directly usable raw
member reading. Its displayed coordinate is the compact classified
whole path, with no independent supplied comparison of its fibres. -/
def reading : Reading host erase source := by
  refine Reading.ofCore verified.domain (Map.identityMap scope.total)
    native.member native.checked verified.shown ?_
  have localRead : (localMember native erase).term.name.thenMap verified.domain.ordinary = erase.thenMap native.member.term.name :=
    Map.equal_of_apply_eq fun point =>
      SignatureLexical.member_reads erase native.code (erase.thenMap native.member.term.name)
        (fun entry => native.member.atParameter (erase.apply entry)) point
  have original : (decodedArgument (Map.identityMap scope.total) native.type native.member).name = native.member.term.name :=
    congrArg native.member.term.name.thenMap (decoded_identity native.code)
  exact (congrArg (fun name => name.thenMap verified.domain.ordinary) verified.shown_projects).trans
    (localRead.trans (congrArg erase.thenMap original.symm))

theorem reading_native : verified.reading.lexical = .core (.member native.code native.member) := rfl

/-- The reader retains the compact fibre member used to encode the
verified path. Only its parameter family is transported. -/
theorem reading_payload {d : Nat} (entry : E.At d) :
    HEq (verified.reading.displayed.apply entry).2 (verified.compactPath.apply entry).2 := by
  have cast_payload {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B) (value : A.family.total.At d) :
      HEq ((castTotal same).apply value).2 value.2 := by
    cases same
    rfl
  exact cast_payload verified.domain_shape.symm (verified.compactPath.apply entry)

def encoded : Map E verified.line.displayed.total :=
  verified.shown.thenMap ((castTotal verified.domain_shape).thenMap
    (SmallDisplayedPaths.encodeMap verified.motive verified.line))

theorem encoded_exact : verified.encoded = verified.path := by
  have restored : verified.shown.thenMap (castTotal verified.domain_shape) = verified.compactPath :=
    congrArg verified.compactPath.thenMap (cast_inverse verified.domain_shape)
  refine (congrArg (fun map => map.thenMap (SmallDisplayedPaths.encodeMap verified.motive verified.line)) restored).trans ?_
  apply Map.equal_of_apply_eq
  intro d entry
  exact Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.encode_decode (verified.path.apply entry).2))

theorem encoded_native : verified.encoded.thenMap verified.line.displayed.projection = (localMember native erase).term.name :=
  (congrArg (fun map => map.thenMap verified.line.displayed.projection) verified.encoded_exact).trans verified.overProof

theorem encoded_faces {d : Nat} (entry : E.At d) (side : Bool) :
    verified.motive.family.total.restrict (verified.encoded.apply entry).2.value (CubeSub.close side) =
      (verified.line.endpoint side).apply ((localMember native erase).term.name.apply entry) :=
  ((verified.encoded.apply entry).2.endpoint side).trans
    (congrArg (verified.line.endpoint side).apply (congrArg (fun map => map.apply entry) verified.encoded_native))

theorem encoded_substitution {F : Context.{u}} (change : Map F E) :
    change.thenMap verified.encoded = change.thenMap verified.path :=
  congrArg change.thenMap verified.encoded_exact

end Frame

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedBetaReading
