import CubicalStrictSmallPathKan
import CubicalRussellPathInduction

namespace NatCubical.Glue.Sections.BasedIdentity.CodedPathMotive

open BoundSides (CubeSub)
open StrictSmallDisplayedPaths (presentation)

universe u v w x y

variable {context : Presheaf.{v}} {ambientBase : Presheaf.{x}} {data : PointedFamily.{u,v} context}
  (ambient : Fibrant.{x,w} ambientBase)

private def encodeNamed {base : Presheaf.{y}} (line : PathLine base ambient.family.projection)
    (named : Fibrant.{y,w} base)
    (sameCode : named = StrictSmallDisplayedPaths.fibrant ambient line) :
    FamilyMap named.family.projection line.displayed.projection (Map.identityMap _) :=
  sameCode.symm ▸ (presentation ambient line).encode

private theorem named_preserves {base : Presheaf.{y}} (line : PathLine base ambient.family.projection)
    (named : Fibrant.{y,w} base)
    (sameCode : named = StrictSmallDisplayedPaths.fibrant ambient line) :
    (encodeNamed ambient line named sameCode).Preserves named.kan (line.kan ambient.kan) := by
  subst named
  exact StrictSmallDisplayedPaths.encode_preserves ambient line

variable (line : PathLine data.based ambient.family.projection)
  (coded : CodedMotive.{u,v,w} data) (sameCode : coded.codes = StrictSmallDisplayedPaths.code ambient line)

include sameCode in
private theorem decode_matches : Russell.decodeFibrant coded.codes = StrictSmallDisplayedPaths.fibrant ambient line :=
  (congrArg Russell.decodeFibrant sameCode).trans (StrictSmallDisplayedPaths.decode_code ambient line)

/-- The literal Russell decoding of the named motive reads the whole
    path value and preserves its specified Kan operation. -/
def encoding : FamilyMap coded.motive.over line.displayed.projection (Map.identityMap _) :=
  encodeNamed ambient line (Russell.decodeFibrant coded.codes) (decode_matches ambient line coded sameCode)

theorem encoding_preserves : (encoding ambient line coded sameCode).Preserves coded.motive.kan (line.kan ambient.kan) :=
  named_preserves ambient line _ (decode_matches ambient line coded sameCode)

/-- Read the complete ambient path of a value in the literal compact name. -/
def encodeDecoded {base : Presheaf.{y}} (line : PathLine base ambient.family.projection) :=
  encodeNamed ambient line (Russell.decodeFibrant (StrictSmallDisplayedPaths.code ambient line))
    (StrictSmallDisplayedPaths.decode_code ambient line)

private def retagValue {base : Presheaf.{y}} {named actual : Fibrant.{y,w} base} (same : named = actual)
    {d : Nat} (value : named.family.total.At d) : actual.family.total.At d :=
  cast (congrArg (fun F => F.family.total.At d) same) value

private theorem retagValue_base {base : Presheaf.{y}} {named actual : Fibrant.{y,w} base} (same : named = actual)
    {d : Nat} (value : named.family.total.At d) : (retagValue same value).1 = value.1 := by
  cases same
  rfl

private theorem retagValue_member {base : Presheaf.{y}} {named actual : Fibrant.{y,w} base} (same : named = actual)
    {d : Nat} (value : named.family.total.At d) : HEq (retagValue same value).2 value.2 := by
  cases same
  rfl

private theorem encodeNamed_value {base : Presheaf.{y}} (line : PathLine base ambient.family.projection)
    (named : Fibrant.{y,w} base) (same : named = StrictSmallDisplayedPaths.fibrant ambient line)
    {d : Nat} (value : named.family.total.At d) :
    (encodeNamed ambient line named same).value.apply value =
      (presentation ambient line).encode.value.apply (retagValue same value) := by
  subst named
  rfl

/-- The same Russell member at the same pulled-back parameter encodes
    the same whole ambient path in both presentations. -/
theorem encoding_precompose {other : Presheaf.{y}} (change : Map other data.based) {d : Nat}
    (old : (Russell.decodeFibrant (StrictSmallDisplayedPaths.code ambient (line.precompose change))).family.total.At d)
    (next : coded.motive.total.At d) (sameBase : next.1 = change.apply old.1)
    (sameMember : (Russell.decoded.reindexFamilyMap coded.codes).value.apply next =
      (Russell.decoded.reindexFamilyMap (StrictSmallDisplayedPaths.code ambient (line.precompose change))).value.apply old) :
    ((encoding ambient line coded sameCode).value.apply next).2.value =
      ((encodeDecoded ambient (line.precompose change)).value.apply old).2.value := by
  let named := decode_matches ambient line coded sameCode
  let pulled := StrictSmallDisplayedPaths.decode_code ambient (line.precompose change)
  let x := retagValue named next
  let y := retagValue pulled old
  let before : (StrictSmallDisplayedPaths.fibrant ambient line).family.total.At d := ⟨change.apply y.1, y.2⟩
  have bases : x.1 = before.1 := (retagValue_base named next).trans
    (sameBase.trans (congrArg change.apply (retagValue_base pulled old).symm))
  have members : HEq x.2 before.2 := (retagValue_member named next).trans
    ((Sigma.ext_iff.mp sameMember).2.trans (retagValue_member pulled old).symm)
  have whole : x = before := Sigma.ext bases members
  have left := encodeNamed_value ambient line _ named next
  have right := encodeNamed_value ambient (line.precompose change) _ pulled old
  exact (congrArg (fun value => value.2.value) left).trans
    ((congrArg (fun value => ((presentation ambient line).encode.value.apply value).2.value) whole).trans
      (congrArg (fun value => value.2.value) right).symm)

variable (method : Map context line.displayed.total)
  (methodAt : ∀ {d} (parameter : context.At d), (method.apply parameter).1 = data.reflValue parameter)

def pathMotive : Motive data := ⟨line.displayed.total, line.displayed.projection, line.kan ambient.kan, method, methodAt⟩

variable (methodReads : coded.method.thenMap (encoding ambient line coded sameCode).value = method)

include methodReads in
private theorem box_read {d : Nat} (argument : data.Based d) :
    (encoding ambient line coded sameCode).mapBox (coded.motive.box argument) =
      (pathMotive ambient line method methodAt).box argument := by
  apply Box.ext_components
  · rfl
  · rfl
  · exact congrArg (fun map => map.apply argument.parameter) methodReads
  · intro _ _ active _
    exact (Extent.empty_elim active).elim

include methodReads in
theorem eliminate_read {d : Nat} (argument : data.Based d) :
    (encoding ambient line coded sameCode).value.apply (coded.motive.eliminate argument) =
      (pathMotive ambient line method methodAt).eliminate argument :=
  (encoding_preserves ambient line coded sameCode _ _).trans
    ((line.kan ambient.kan).compose_equal (box_read ambient line coded sameCode method methodAt methodReads argument) _ _)

include methodReads in
/-- Encoding of the actual named J reads the complete chosen filler,
    with the original method and the same contraction. -/
theorem filler_read {d : Nat} (argument : data.Based d) :
    (encoding ambient line coded sameCode).value.apply (coded.motive.filler argument) =
      (pathMotive ambient line method methodAt).filler argument :=
  (FamilyMap.Preserves.filling (encoding ambient line coded sameCode) (encoding_preserves ambient line coded sameCode)
    (fun _ => ⟨.literal 0 false, rfl⟩) _ _).trans
    ((line.kan ambient.kan).cchmFilling.fill_equal (box_read ambient line coded sameCode method methodAt methodReads argument) _ _)

end NatCubical.Glue.Sections.BasedIdentity.CodedPathMotive
