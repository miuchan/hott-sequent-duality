import CubicalSignatureNativePrefixCodeLineTableMaps
import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeRawSignedTableMaps

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCodeLineSignedTables (domain parameter value table name name_coordinate)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap cylinder_endpoint)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixProductBinderSections (curryMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SmallDisplayedProducts (encodeMap decodeMap)
open DependentProduct (Section evaluate evaluate_eq)

universe u
noncomputable section

/-- A named signed lift on a display gives its literal signed
    pullback, retaining the exact original endpoint injection. -/
def pullbackOfLift {A V E : Context.{u}} {over : Map V (Cylinder A)} {project : Map E A}
    {side : Bool} (embed : FamilyMap project over (endpointMap A side)) (lift : embed.Lift) :
    TotalPullback over (endpointMap A side) embed.value project where
  square := Map.equal_of_apply_eq embed.over
  unpack := liftMap lift ((endpointMap A side).pullbackForget over) ((endpointMap A side).pullbackProjection over)
    (fun point => point.property.symm)
  unpack_left := Map.equal_of_apply_eq fun point => lift.lift_value point.val.2 point.val.1 point.property.symm
  unpack_right := Map.equal_of_apply_eq fun point => lift.lift_parameter point.val.2 point.val.1 point.property.symm
  unpack_pair x := lift.ext (lift.lift_parameter (project.apply x) (embed.value.apply x) (embed.over x))
    (lift.lift_value (project.apply x) (embed.value.apply x) (embed.over x))

variable {A B V E : Context.{u}} (side : Bool)
  (over : Map V (Cylinder A)) (embed : Map E V) (project : Map E A)
  (chart : TotalPullback over (endpointMap A side) embed project)
  (change : Map A B) (target : Fibrant.{u+1,u} B) (bodyArrow : FamilyMap project target.family.projection change)

private abbrev slotDomain (B : Context.{u}) := domain B side
private abbrev targetValue := (value B side target).family
private abbrev base := over.thenMap (cylinderMap change)

/-- The pullback that names an original raw point together with a
    signed slot in the moved cylinder. -/
abbrev Input := (slotDomain side B).projection.pullback (base over change)

private abbrev inputSlot := (slotDomain side B).projection.pullbackForget (base over change)
private abbrev inputValue := (slotDomain side B).projection.pullbackProjection (base over change)
private abbrev inputArity :=
  (inputValue side over change).thenMap (over.thenMap (SignatureAlgebraMapCubes.forget A 1))

private theorem readFits :
    (inputValue side over change).thenMap over = (inputArity side over change).thenMap (endpointMap A side) := by
  apply Map.equal_of_apply_eq
  intro d x
  exact Prod.ext rfl ((congrArg Prod.snd x.property).symm.trans x.val.2.2.down)

/-- Read the actual original signed component of a raw point. This
    uses only the given signed pullback square. -/
def readSource : Map (Input side over change) E :=
  chart.lift (inputValue side over change) (inputArity side over change) (readFits side over change)

theorem readSource_base {d : Nat} (x : (Input side over change).At d) :
    project.apply ((readSource side over embed project chart change).apply x) = (over.apply x.val.1).1 :=
  congrArg (fun m => m.apply x) (chart.lift_right (inputValue side over change) (inputArity side over change) (readFits side over change))

theorem readSource_include {d : Nat} (x : (Input side over change).At d) :
    embed.apply ((readSource side over embed project chart change).apply x) = x.val.1 :=
  congrArg (fun m => m.apply x) (chart.lift_left (inputValue side over change) (inputArity side over change) (readFits side over change))

private abbrev transported := (readSource side over embed project chart change).thenMap bodyArrow.value

private theorem transported_base {d : Nat} (x : (Input side over change).At d) :
    target.family.projection.apply ((transported side over embed project chart change target bodyArrow).apply x) =
      (parameter B side).apply ((inputSlot side over change).apply x) :=
  (bodyArrow.over ((readSource side over embed project chart change).apply x)).trans
    ((congrArg change.apply (readSource_base side over embed project chart change x)).trans (congrArg Prod.fst x.property).symm)

private abbrev targetChart := target.family.reindexFamilyMap (parameter B side)
private abbrev targetLift := target.family.reindexLift (parameter B side)

/-- The actual table body takes the source's original signed value
    through the prescribed endpoint arrow. -/
def body : Map (Input side over change) (targetValue side target).total :=
  liftMap (targetLift side target) (inputSlot side over change)
    (transported side over embed project chart change target bodyArrow)
    (transported_base side over embed project chart change target bodyArrow)

theorem body_slot :
    (body side over embed project chart change target bodyArrow).thenMap (targetValue side target).projection =
      inputSlot side over change :=
  Map.equal_of_apply_eq fun x => (targetLift side target).lift_parameter _ _
    (transported_base side over embed project chart change target bodyArrow x)

theorem body_reads {d : Nat} (x : (Input side over change).At d) :
    (targetChart side target).value.apply ((body side over embed project chart change target bodyArrow).apply x) =
      bodyArrow.value.apply ((readSource side over embed project chart change).apply x) :=
  (targetLift side target).lift_value _ _ (transported_base side over embed project chart change target bodyArrow x)

private abbrev curried :=
  curryMap (slotDomain side B).projection (targetValue side target).projection (base over change)
    (body side over embed project chart change target bodyArrow) (body_slot side over embed project chart change target bodyArrow)

/-- The actual map from an arbitrary raw display into the signed
    table. The source need not be fibrant. -/
def map : FamilyMap over (table B side target).projection (cylinderMap change) :=
  ⟨(curried side over embed project chart change target bodyArrow).thenMap
    (decodeMap (slotDomain side B) (targetValue side target)), fun _ => rfl⟩

private abbrev encode := encodeMap (slotDomain side B) (targetValue side target)

abbrev Slot (B : Context.{u}) := (slotDomain side B).total

def probe {d e : Nat} (x : V.At d) (sub : CubeSub d e) (slot : (Slot side B).At e)
    (named : slot.1 = (Cylinder B).restrict ((base over change).apply x) sub) : (Input side over change).At e :=
  ⟨(V.restrict x sub, slot), named.trans ((base over change).natural x sub)⟩

/-- Each entire curried coordinate is exactly the original probe,
    including arbitrary substitutions into a signed clock. -/
theorem map_coordinate {d e : Nat} (x : V.At d) (sub : CubeSub d e) (slot : (Slot side B).At e)
    (named : slot.1 = (Cylinder B).restrict ((base over change).apply x) sub) :
    (((encode side target).apply ((map side over embed project chart change target bodyArrow).value.apply x)).2.apply sub slot named) =
      (body side over embed project chart change target bodyArrow).apply (probe side over change x sub slot named) :=
  congrArg (fun chosen => chosen.apply sub slot named)
    (SmallDisplayedProducts.Member.encode_decode ((curried side over embed project chart change target bodyArrow).apply x).2)

private theorem readSource_atSign {d : Nat} (x : (Input side over change).At d) (point : E.At d)
    (found : x.val.1 = embed.apply point) :
    (readSource side over embed project chart change).apply x = point := by
  apply chart.ext_at
  · exact (readSource_include side over embed project chart change x).trans found
  · exact (readSource_base side over embed project chart change x).trans
      ((congrArg (fun raw => (over.apply raw).1) found).trans
        (congrArg (fun m => (m.apply point).1) chart.square))

/-- At the given original sign the raw table map names the
    prescribed endpoint value exactly. -/
theorem map_signed :
    embed.thenMap (map side over embed project chart change target bodyArrow).value =
      bodyArrow.value.thenMap (name B side target) := by
  apply Map.equal_of_apply_eq
  intro d x
  let entered := embed.apply x
  let changed := bodyArrow.value.apply x
  let arrow := map side over embed project chart change target bodyArrow
  let first := arrow.value.apply entered
  let next := (name B side target).apply changed
  let decode := decodeMap (slotDomain side B) (targetValue side target)
  let code := encode side target
  have bases : first.1 = next.1 :=
    (arrow.over entered).trans
      ((congrArg (fun m => (cylinderMap change).apply (m.apply x)) chart.square).trans
        ((congrArg (fun m => m.apply (project.apply x)) (cylinder_endpoint change side)).trans
          (congrArg (endpointMap B side).apply (bodyArrow.over x).symm)))
  have same : code.apply first = code.apply next := by
    refine Sigma.ext bases (Section.dependent_ext bases ?_)
    intro e sub slot here there
    have named : slot.1 = (Cylinder B).restrict ((base over change).apply entered) sub :=
      here.trans (congrArg (fun cube => (Cylinder B).restrict cube sub) (arrow.over entered))
    let read := targetChart side target
    let chosen := probe side over change entered sub slot named
    apply (targetLift side target).ext
    · exact ((code.apply first).2.atArgument sub slot here).trans ((code.apply next).2.atArgument sub slot there).symm
    · refine (congrArg read.value.apply
        (map_coordinate side over embed project chart change target bodyArrow entered sub slot named)).trans ?_
      refine (body_reads side over embed project chart change target bodyArrow chosen).trans ?_
      have reads := readSource_atSign side over embed project chart change chosen (E.restrict x sub) (embed.natural x sub)
      exact (congrArg bodyArrow.value.apply reads).trans
        ((bodyArrow.value.natural x sub).symm.trans (name_coordinate B side target changed sub slot there).symm)
  exact (SmallDisplayedProducts.decodeMap_encodeMap _ _ first).symm.trans
    ((congrArg decode.apply same).trans (SmallDisplayedProducts.decodeMap_encodeMap _ _ next))

private abbrev ToTable := FamilyMap over (table B side target).projection (cylinderMap change)

private theorem coordinate_reads (arrow : ToTable side over change target)
    (reads : embed.thenMap arrow.value = bodyArrow.value.thenMap (name B side target))
    {d e : Nat} (point : V.At d) (sub : CubeSub d e) (slot : (Slot side B).At e)
    (named : slot.1 = (Cylinder B).restrict (arrow.value.apply point).1 sub) :
    (targetChart side target).value.apply
      (((encode side target).apply (arrow.value.apply point)).2.apply sub slot named) =
    bodyArrow.value.apply ((readSource side over embed project chart change).apply
      (probe side over change point sub slot (named.trans (congrArg (fun cube => (Cylinder B).restrict cube sub)
        (arrow.over point))))) := by
  let code := encode side target
  let read := targetChart side target
  let current := code.apply (arrow.value.apply point)
  let large := DependentProduct.displayed (slotDomain side B).projection (targetValue side target).projection
  let moved := large.total.restrict current sub
  let pulled := probe side over change point sub slot (named.trans
    (congrArg (fun cube => (Cylinder B).restrict cube sub) (arrow.over point)))
  let sourceEnd := (readSource side over embed project chart change).apply pulled
  let targetEnd := bodyArrow.value.apply sourceEnd
  let atEnd := code.apply ((name B side target).apply targetEnd)
  have namedMoved : slot.1 = moved.1 := named
  have readAtIdentity : evaluate moved slot namedMoved = current.2.apply sub slot named :=
    current.2.congruent (fun axis valuation =>
      congrArg (fun (cube : CubeSub d e) => (cube axis).erase.eval valuation) (cube_right_identity sub)) slot
      (named.trans (congrArg ((Cylinder B).restrict current.1) (cube_right_identity sub)).symm) named
  have onSign : arrow.value.apply (V.restrict point sub) = (name B side target).apply targetEnd :=
    (congrArg arrow.value.apply (readSource_include side over embed project chart change pulled).symm).trans
      (congrArg (fun map => map.apply sourceEnd) reads)
  have moved_end : moved = atEnd :=
    (code.natural (arrow.value.apply point) sub).trans
      (congrArg code.apply ((arrow.value.natural point sub).trans onSign))
  have namedEnd := namedMoved.trans (congrArg Sigma.fst moved_end)
  refine (congrArg read.value.apply (readAtIdentity.symm.trans (evaluate_eq moved_end rfl namedMoved namedEnd))).trans ?_
  exact (name_coordinate B side target targetEnd CubeSub.identity slot
    (namedEnd.trans ((Cylinder B).identity atEnd.1).symm)).trans (target.family.total.identity targetEnd)

/-- The arbitrary raw map to the signed table is uniquely determined
    by its original strip of signed values and the given base map. -/
theorem map_unique (arrow : ToTable side over change target)
    (reads : embed.thenMap arrow.value = bodyArrow.value.thenMap (name B side target)) :
    arrow = map side over embed project chart change target bodyArrow := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let first := arrow.value.apply point
  let chosen := map side over embed project chart change target bodyArrow
  let next := chosen.value.apply point
  let decode := decodeMap (slotDomain side B) (targetValue side target)
  let code := encode side target
  have bases : first.1 = next.1 := (arrow.over point).trans (chosen.over point).symm
  have tables : code.apply first = code.apply next := by
    refine Sigma.ext bases (Section.dependent_ext bases ?_)
    intro e sub slot before after
    apply (targetLift side target).ext
    · exact ((code.apply first).2.atArgument sub slot before).trans ((code.apply next).2.atArgument sub slot after).symm
    · exact (coordinate_reads side over embed project chart change target bodyArrow arrow reads point sub slot before).trans
        (coordinate_reads side over embed project chart change target bodyArrow chosen
          (map_signed side over embed project chart change target bodyArrow) point sub slot after).symm
  exact (SmallDisplayedProducts.decodeMap_encodeMap _ _ first).symm.trans
    ((congrArg decode.apply tables).trans (SmallDisplayedProducts.decodeMap_encodeMap _ _ next))

end
end NatCubical.Glue.Sections.SignatureNativeRawSignedTableMaps
