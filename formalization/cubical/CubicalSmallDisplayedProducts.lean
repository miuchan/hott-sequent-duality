import CubicalPresheafPiBaseChange
import CubicalRussellDecoding
import CubicalFibrantReindexIso

namespace NatCubical.Glue.Sections.SmallDisplayedProducts

open BoundSides (CubeSub)

universe w u v z

variable {context : Presheaf.{w}} (domain : Displayed.{w,u} context)
  (codomain : Displayed.{max w u,v} domain.total)

abbrev Coordinates {d : Nat} (parameter : context.At d) : Type (max u v) :=
  ∀ {e} (sub : CubeSub d e) (argument : domain.fibre (context.restrict parameter sub)),
    codomain.fibre (⟨context.restrict parameter sub, argument⟩ : domain.total.At e)

variable {domain codomain} {parameter : context.At d}

def readCoordinate (coordinates : Coordinates domain codomain parameter) (sub : CubeSub d e)
    (argument : domain.total.At e) (over : domain.projection.apply argument = context.restrict parameter sub) :
    codomain.total.At e := by
  obtain ⟨base, fibre⟩ := argument
  change base = context.restrict parameter sub at over
  subst base
  exact ⟨⟨context.restrict parameter sub, fibre⟩, coordinates sub fibre⟩

theorem readCoordinate_at (coordinates : Coordinates domain codomain parameter) (sub : CubeSub d e)
    (argument : domain.total.At e) (over : domain.projection.apply argument = context.restrict parameter sub) :
    codomain.projection.apply (readCoordinate coordinates sub argument over) = argument := by
  obtain ⟨base, fibre⟩ := argument
  change base = context.restrict parameter sub at over
  subst base
  rfl

/-- The two section laws on fibre coordinates at a fixed base cube. -/
def Tests (domain : Displayed.{w,u} context) (codomain : Displayed.{max w u,v} domain.total)
    {d : Nat} (parameter : context.At d) (coordinates : Coordinates domain codomain parameter) : Prop :=
  (∀ {e f} (sub : CubeSub d e) (arg : domain.total.At e)
    (atArg : domain.projection.apply arg = context.restrict parameter sub)
    (next : CubeSub e f) (atNext : domain.projection.apply (domain.total.restrict arg next) =
      context.restrict parameter (sub.thenDo next)),
    codomain.total.restrict (readCoordinate coordinates sub arg atArg) next =
      readCoordinate coordinates (sub.thenDo next) (domain.total.restrict arg next) atNext) ∧
  (∀ {e} {sub next : CubeSub d e}, CubeEquivalent sub next →
    ∀ (arg : domain.total.At e) (atArg : domain.projection.apply arg = context.restrict parameter sub)
      (atNext : domain.projection.apply arg = context.restrict parameter next),
      readCoordinate coordinates sub arg atArg = readCoordinate coordinates next arg atNext)

/-- A small dependent function is the subtype of its local fibre
coordinates satisfying the section laws. This presentation allows
strict comparison of the fibre after a context change. -/
def Member (domain : Displayed.{w,u} context) (codomain : Displayed.{max w u,v} domain.total)
    {d : Nat} (parameter : context.At d) : Type (max u v) :=
  {coordinates : Coordinates domain codomain parameter // Tests domain codomain parameter coordinates}

namespace Member

abbrev coordinates (member : Member domain codomain parameter) : Coordinates domain codomain parameter := member.val

def encode (member : Member domain codomain parameter) :
    DependentProduct.Section domain.projection codomain.projection parameter where
  apply := readCoordinate member.coordinates
  atArgument := readCoordinate_at member.coordinates
  natural := member.property.1
  congruent := member.property.2

private def smallCoordinates
    (member : DependentProduct.Section domain.projection codomain.projection parameter) :
    Coordinates domain codomain parameter :=
  fun sub argument =>
    let pair := (⟨context.restrict parameter sub, argument⟩ : domain.total.At _)
    cast (congrArg codomain.fibre (member.atArgument sub pair rfl)) (member.apply sub pair rfl).2

private theorem cast_heq {A B : Type v} (same : A = B) (value : A) : HEq (cast same value) value := by
  cases same
  rfl

theorem reads_smallCoordinates
    (member : DependentProduct.Section domain.projection codomain.projection parameter)
    (sub : CubeSub d e) (argument : domain.total.At e)
    (over : domain.projection.apply argument = context.restrict parameter sub) :
    readCoordinate (smallCoordinates member) sub argument over = member.apply sub argument over := by
  obtain ⟨base, fibre⟩ := argument
  change base = context.restrict parameter sub at over
  subst base
  change (⟨_, _⟩ : codomain.total.At e) = member.apply sub ⟨_, fibre⟩ rfl
  refine Sigma.ext (member.atArgument sub ⟨_, fibre⟩ rfl).symm ?_
  exact cast_heq _ _

def decode (member : DependentProduct.Section domain.projection codomain.projection parameter) :
    Member domain codomain parameter := by
  refine ⟨smallCoordinates member, ?_, ?_⟩
  · intro e f sub arg over next atNext
    rw [reads_smallCoordinates, reads_smallCoordinates]
    exact member.natural sub arg over next atNext
  · intro e sub next same arg over atNext
    rw [reads_smallCoordinates, reads_smallCoordinates]
    exact member.congruent same arg over atNext

theorem encode_decode (member : DependentProduct.Section domain.projection codomain.projection parameter) :
    (decode member).encode = member := by
  apply DependentProduct.Section.ext
  exact reads_smallCoordinates member

theorem decode_encode (member : Member domain codomain parameter) : decode member.encode = member := by
  cases member
  rfl

theorem decode_heq {other : context.At d}
    {first : DependentProduct.Section domain.projection codomain.projection parameter}
    {next : DependentProduct.Section domain.projection codomain.projection other}
    (parameters : parameter = other) (same : HEq first next) : HEq (decode first) (decode next) := by
  subst other
  cases same
  rfl

def restrict (member : Member domain codomain parameter) (sub : CubeSub d e) :
    Member domain codomain (context.restrict parameter sub) :=
  decode (member.encode.restrict sub)

end Member

variable (domain codomain)

def displayed : Displayed.{w,max u v} context where
  fibre := Member domain codomain
  restrict := Member.restrict
  identity member :=
    (Member.decode_heq (context.identity _) member.encode.restrict_identity).trans (heq_of_eq member.decode_encode)
  compose {d e f parameter} member first next := by
    change HEq (Member.decode (Member.encode (Member.decode (member.encode.restrict first)) |>.restrict next))
      (Member.decode (member.encode.restrict (first.thenDo next)))
    rw [Member.encode_decode]
    exact Member.decode_heq (context.compose parameter first next) (member.encode.restrict_compose first next)
  congruent := by
    intro d e parameter member first next compatible
    exact Member.decode_heq (context.congruent parameter compatible) (member.encode.restrict_congruent compatible)

def encodeMap : Map (displayed domain codomain).total
    (DependentProduct.displayed domain.projection codomain.projection).total where
  apply parameter := ⟨parameter.1, parameter.2.encode⟩
  natural parameter sub :=
    Sigma.ext rfl (heq_of_eq (Member.encode_decode (parameter.2.encode.restrict sub)).symm)

def decodeMap : Map (DependentProduct.displayed domain.projection codomain.projection).total
    (displayed domain codomain).total where
  apply parameter := ⟨parameter.1, Member.decode parameter.2⟩
  natural parameter sub := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact congrArg (fun member => Member.decode (member.restrict sub)) (Member.encode_decode parameter.2)

theorem encodeMap_decodeMap (value : (DependentProduct.displayed domain.projection codomain.projection).total.At d) :
    (encodeMap domain codomain).apply ((decodeMap domain codomain).apply value) = value :=
  Sigma.ext rfl (heq_of_eq (Member.encode_decode value.2))

theorem decodeMap_encodeMap (value : (displayed domain codomain).total.At d) :
    (decodeMap domain codomain).apply ((encodeMap domain codomain).apply value) = value :=
  Sigma.ext rfl (heq_of_eq (Member.decode_encode value.2))

def presentation :
    FamilyMap.Presentation (DependentProduct.displayed domain.projection codomain.projection).projection
      (displayed domain codomain).projection where
  encode := ⟨encodeMap domain codomain, fun _ => rfl⟩
  decode := ⟨decodeMap domain codomain, fun _ => rfl⟩
  encode_decode := encodeMap_decodeMap domain codomain
  decode_encode := decodeMap_encodeMap domain codomain

/-- Preserve the chosen composition of the ordinary dependent product
    by using the actual inverse maps on displayed total spaces. -/
def fibrant (domain : Fibrant.{w,u} context)
    (codomain : Fibrant.{max w u,v} domain.family.total) : Fibrant.{w,max u v} context where
  family := displayed domain.family codomain.family
  kan := (presentation domain.family codomain.family).kan (domain.pi codomain).kan

def code (domain : Fibrant.{w,u} context)
    (codomain : Fibrant.{max w u,u} domain.family.total) : Map context russellUniverse.{u} :=
  (fibrant domain codomain).classify

theorem decode_code (domain : Fibrant.{w,u} context) (codomain : Fibrant.{max w u,u} domain.family.total) :
    Russell.decodeFibrant (code domain codomain) = fibrant domain codomain :=
  Russell.decodeFibrant_classify _

section Terms

def abstract (body : Map domain.total codomain.total)
    (over : ∀ {d} (argument : domain.total.At d), (body.apply argument).1 = argument) :
    Map context (displayed domain codomain).total :=
  (DependentProduct.abstract (a := domain.projection) (b := codomain.projection) body over).thenMap
    (decodeMap domain codomain)

theorem abstract_at (body : Map domain.total codomain.total)
    (over : ∀ {d} (argument : domain.total.At d), (body.apply argument).1 = argument)
    (parameter : context.At d) : ((abstract domain codomain body over).apply parameter).1 = parameter := rfl

def openBody (function : Map context (displayed domain codomain).total)
    (over : ∀ {d} (parameter : context.At d), (function.apply parameter).1 = parameter) :
    Map domain.total codomain.total :=
  DependentProduct.applyMap (function.thenMap (encodeMap domain codomain)) over

theorem openBody_at (function : Map context (displayed domain codomain).total)
    (over : ∀ {d} (parameter : context.At d), (function.apply parameter).1 = parameter)
    (argument : domain.total.At d) : ((openBody domain codomain function over).apply argument).1 = argument :=
  DependentProduct.applyMap_at (function.thenMap (encodeMap domain codomain)) over argument

theorem beta (body : Map domain.total codomain.total)
    (over : ∀ {d} (argument : domain.total.At d), (body.apply argument).1 = argument) :
    openBody domain codomain (abstract domain codomain body over) (abstract_at domain codomain body over) = body := by
  apply Map.equal_of_apply_eq
  intro d argument
  let parameter := domain.projection.apply argument
  let ordinary := DependentProduct.abstract (a := domain.projection) (b := codomain.projection) body over
  exact DependentProduct.evaluate_eq (encodeMap_decodeMap domain codomain (ordinary.apply parameter)) rfl rfl rfl

theorem eta (function : Map context (displayed domain codomain).total)
    (over : ∀ {d} (parameter : context.At d), (function.apply parameter).1 = parameter) :
    abstract domain codomain (openBody domain codomain function over) (openBody_at domain codomain function over) =
      function := by
  let large := function.thenMap (encodeMap domain codomain)
  have same := DependentProduct.abstraction_eta (a := domain.projection) (b := codomain.projection)
    large (fun parameter => over parameter)
  exact (congrArg (fun value => value.thenMap (decodeMap domain codomain)) same).trans
    (Map.equal_of_apply_eq fun parameter => decodeMap_encodeMap domain codomain (function.apply parameter))

end Terms

section BaseChange

variable {new : Presheaf.{z}} (change : Map new context)
  (domainCode : Fibrant.{w,u} context) (codomainCode : Fibrant.{max w u,v} domainCode.family.total)

abbrev pulledDomain := domainCode.reindex change
abbrev pulledCodomain := codomainCode.reindex (domainCode.family.reindexFamilyMap change).value

private def forwardLift (presentation : FamilyMap.Presentation
    (DependentProduct.displayed domain.projection codomain.projection).projection (displayed domain codomain).projection) :
    presentation.encode.Lift where
  lift _ value _ := presentation.decode.value.apply value
  lift_parameter _ value named := (presentation.decode.over value).trans named
  lift_value _ value _ := presentation.encode_decode value
  ext _ values := (presentation.decode_encode _).symm.trans
    ((congrArg presentation.decode.value.apply values).trans (presentation.decode_encode _))

private def backwardLift (presentation : FamilyMap.Presentation
    (DependentProduct.displayed domain.projection codomain.projection).projection (displayed domain codomain).projection) :
    presentation.decode.Lift where
  lift _ value _ := presentation.encode.value.apply value
  lift_parameter _ value named := (presentation.encode.over value).trans named
  lift_value _ value _ := presentation.decode_encode value
  ext _ values := (presentation.encode_decode _).symm.trans
    ((congrArg presentation.encode.value.apply values).trans (presentation.encode_decode _))

def reindexedMap :
    FamilyMap (fibrant (pulledDomain change domainCode) (pulledCodomain change domainCode codomainCode)).family.projection
      (fibrant domainCode codomainCode).family.projection change :=
  (((presentation (pulledDomain change domainCode).family (pulledCodomain change domainCode codomainCode).family).encode).thenFamily
      (domainCode.reindexedPiMap codomainCode change)).thenFamily
      (presentation domainCode.family codomainCode.family).decode

def reindexedLift : (reindexedMap change domainCode codomainCode).Lift :=
  ((forwardLift _ _ _).thenLift (domainCode.reindexedPiLift codomainCode change)).thenLift (backwardLift _ _ _)

theorem reindexed_preserves :
    (reindexedMap change domainCode codomainCode).Preserves
      (fibrant (pulledDomain change domainCode) (pulledCodomain change domainCode codomainCode)).kan
      (fibrant domainCode codomainCode).kan :=
  FamilyMap.Preserves.thenFamily
    (FamilyMap.Preserves.thenFamily
      ((presentation (pulledDomain change domainCode).family (pulledCodomain change domainCode codomainCode).family).encode_preserves _)
      (domainCode.reindexedPi_preserves codomainCode change))
    ((presentation domainCode.family codomainCode.family).decode_preserves _)

/-- The small Π has the canonical Cartesian comparison, and both
    maps preserve the chosen Kan composition. -/
def reindexIso :
    FibrantIso (fibrant (pulledDomain change domainCode) (pulledCodomain change domainCode codomainCode))
      ((fibrant domainCode codomainCode).reindex change) :=
  Fibrant.reindexIso (reindexedMap change domainCode codomainCode)
    (reindexedLift change domainCode codomainCode) (reindexed_preserves change domainCode codomainCode)

end BaseChange

end NatCubical.Glue.Sections.SmallDisplayedProducts
