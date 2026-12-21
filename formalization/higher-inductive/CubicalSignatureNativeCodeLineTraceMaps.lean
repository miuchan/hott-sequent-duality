import CubicalSignatureNativeRelativeTraceComposition
import CubicalSignatureParameterizedMapLines
import CubicalSignatureAdaptiveCoverLifting

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineTraceMaps

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeAlgebraMaps (IdentityField UniverseField)
open SignatureCodeIdentityMapCubes (Square squares)
open SignatureAlgebraMapCubes (At maps paths endMap thenMap constant readLine readLine_end asParamRelative)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u v

noncomputable section

private def pair (first next : Presheaf.{v}) : Presheaf.{v} where
  At d := first.At d × next.At d
  restrict point sub := (first.restrict point.1 sub, next.restrict point.2 sub)
  identity point := Prod.ext (first.identity point.1) (next.identity point.2)
  compose point one two := Prod.ext (first.compose point.1 one two) (next.compose point.2 one two)
  congruent := by
    intro d e point one two same
    exact Prod.ext (first.congruent point.1 same) (next.congruent point.2 same)

section Squares

variable {source target : IdentityField.{u}} (base : Map source.base target.base)

abbrev EndpointMaps : Presheaf.{u+1} := pair
  (maps (source := source.endpoint false) (target := target.endpoint false) base)
  (maps (source := source.endpoint true) (target := target.endpoint true) base)

abbrev CrossMaps : Presheaf.{u+1} := maps (source := source.endpoint false) (target := target.endpoint true) base

abbrev CrossPaths : Presheaf.{u+1} := paths (source := source.endpoint false) (target := target.endpoint true) base

/-- The lower boundary postcomposes by target transport. The upper boundary precomposes
    by source transport, using the same entire exterior cube on both sides. -/
def transportBoundary : Map (EndpointMaps base) (pair (CrossMaps base) (CrossMaps base)) where
  apply pair := (thenMap pair.1 (constant target.transport.forward), thenMap (constant source.transport.forward) pair.2)
  natural _ _ := rfl

def endpointPair : Map (CrossPaths base) (pair (CrossMaps base) (CrossMaps base)) where
  apply path := ((endMap (source := source.endpoint false) (target := target.endpoint true) base false).apply path,
    (endMap (source := source.endpoint false) (target := target.endpoint true) base true).apply path)
  natural path sub := Prod.ext ((endMap (source := source.endpoint false) (target := target.endpoint true) base false).natural path sub)
    ((endMap (source := source.endpoint false) (target := target.endpoint true) base true).natural path sub)

abbrev pullbackSpace := (endpointPair base).pullback (transportBoundary base)

def readSquare {rank : Nat} (square : Square base rank) : (pullbackSpace base).At rank :=
  ⟨((square.lower, square.upper), square.path), Prod.ext square.atFalse square.atTrue⟩

def writeSquare {rank : Nat} (point : (pullbackSpace base).At rank) : Square base rank :=
  ⟨point.val.1.1, point.val.1.2, point.val.2, congrArg Prod.fst point.property, congrArg Prod.snd point.property⟩

theorem read_writeSquare {rank : Nat} (point : (pullbackSpace base).At rank) : readSquare base (writeSquare base point) = point :=
  Subtype.ext rfl

theorem write_readSquare {rank : Nat} (square : Square base rank) : writeSquare base (readSquare base square) = square :=
  Square.ext rfl rfl rfl

theorem readSquare_restrict {rank degree : Nat} (square : Square base rank) (sub : CubeSub rank degree) :
    (pullbackSpace base).restrict (readSquare base square) sub = readSquare base (SignatureCodeIdentityMapCubes.restrict square sub) :=
  Subtype.ext rfl

theorem writeSquare_restrict {rank degree : Nat} (point : (pullbackSpace base).At rank) (sub : CubeSub rank degree) :
    SignatureCodeIdentityMapCubes.restrict (writeSquare base point) sub = writeSquare base ((pullbackSpace base).restrict point sub) :=
  Square.ext rfl rfl rfl

/-- The square presheaf is the literal pullback of the full mapping-path endpoints along
    the two actual decoded transport operations. -/
def squareIso : Iso (squares base) (pullbackSpace base) where
  forward := ⟨readSquare base, readSquare_restrict base⟩
  backward := ⟨writeSquare base, writeSquare_restrict base⟩
  backward_forward := write_readSquare base
  forward_backward := read_writeSquare base

theorem relative_lower {rank : Nat} (square : Square base rank) : (readLine square.path).atEnd false =
    asParamRelative (thenMap square.lower (constant target.transport.forward)) :=
  (readLine_end square.path false).trans (congrArg asParamRelative square.atFalse)

theorem relative_upper {rank : Nat} (square : Square base rank) : (readLine square.path).atEnd true =
    asParamRelative (thenMap (constant source.transport.forward) square.upper) :=
  (readLine_end square.path true).trans (congrArg asParamRelative square.atTrue)

end Squares

section NativeFields

open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix baseProjection)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeGraph universeName MatchingLine codeIdentityLine_graph)
open SignatureMixedDependentChoices (OverMap join split split_join)
open SignatureNativeAlgebraFieldMaps (CodeEntry identityAt)

abbrev initial (B : Context.{u}) := Scope.empty B
abbrev afterFirst (B : Context.{u}) := (initial B).bind .universeType
abbrev afterSecond (B : Context.{u}) := (afterFirst B).bind .universeType

abbrev lowerEntry (B : Context.{u}) : CodeEntry (afterSecond B) 1 := (CodeEntry.fresh (initial B)).weaken .universeType
abbrev upperEntry (B : Context.{u}) : CodeEntry (afterSecond B) 0 := CodeEntry.fresh (afterFirst B)

abbrev pathType (B : Context.{u}) := TypeForm.codeIdentity (lowerEntry B).code (upperEntry B).code

def writtenPath : RawType := .codeIdentity (.variable 1) (.variable 0)

def written : List RawType := [.typeUniverse, .typeUniverse, writtenPath]

theorem pathChecks (host : Host.{u}) (B : Context.{u}) : RawType.Derives host (afterSecond B) writtenPath (pathType B) :=
  .codeIdentity ((lowerEntry B).read host) ((upperEntry B).read host)

abbrev endFields (host : Host.{u}) (B : Context.{u}) : Fields host ((afterSecond B).bind (pathType B)) [] := .empty _

abbrev pathFields (host : Host.{u}) (B : Context.{u}) : Fields host (afterSecond B) [writtenPath] :=
  .extend (pathType B) (pathChecks host B) (endFields host B)

abbrev secondFields (host : Host.{u}) (B : Context.{u}) : Fields host (afterFirst B) [.typeUniverse, writtenPath] :=
  .extend .universeType (.typeUniverse _) (pathFields host B)

def fields (host : Host.{u}) (B : Context.{u}) : Fields host (initial B) written :=
  .extend .universeType (.typeUniverse _) (secondFields host B)

variable {B : Context.{u}}

private theorem lower_name (first : Graph (TypeForm.universeType (Γ := (initial B).total)) (Map.identityMap B))
    (second : Graph (TypeForm.universeType (Γ := (afterFirst B).total)) first.lift) :
    second.lift.thenMap (lowerEntry B).code.name = universeName first := by
  calc
    _ = second.lift.thenMap ((baseProjection (scope := afterFirst B) .universeType).thenMap (CodeEntry.fresh (initial B)).code.name) :=
      congrArg second.lift.thenMap ((CodeEntry.fresh (initial B)).weaken_name .universeType)
    _ = first.lift.thenMap (CodeEntry.fresh (initial B)).code.name :=
      congrArg (fun parameter => parameter.thenMap (CodeEntry.fresh (initial B)).code.name) second.lift_over
    _ = universeName first := CodeEntry.fresh_name (scope := initial B) first

private theorem upper_name (first : Graph (TypeForm.universeType (Γ := (initial B).total)) (Map.identityMap B))
    (second : Graph (TypeForm.universeType (Γ := (afterFirst B).total)) first.lift) :
    second.lift.thenMap (upperEntry B).code.name = universeName second :=
  CodeEntry.fresh_name (scope := afterFirst B) second

/-- Three actual selected values of the native declarations in their original binder scopes. -/
structure Realization (B : Context.{u}) where
  first : Graph (TypeForm.universeType (Γ := (initial B).total)) (Map.identityMap B)
  second : Graph (TypeForm.universeType (Γ := (afterFirst B).total)) first.lift
  path : Graph (pathType B) second.lift

namespace Realization

variable (value : Realization B)

abbrev identity : IdentityField.{u} := identityAt value.path

theorem lowerCode : (value.identity.endpoint false).code = universeName value.first := lower_name value.first value.second

theorem upperCode : (value.identity.endpoint true).code = universeName value.second := upper_name value.first value.second

def endChart (host : Host.{u}) : OverMap (basePrefix (endFields host B)) value.path.lift :=
  ⟨value.path.lift, rfl⟩

def pathChart (host : Host.{u}) : OverMap (basePrefix (pathFields host B)) value.second.lift :=
  join (formed := pathType B) (basePrefix (endFields host B)) value.path (value.endChart host)

def secondChart (host : Host.{u}) : OverMap (basePrefix (secondFields host B)) value.first.lift :=
  join (formed := TypeForm.universeType (Γ := (afterFirst B).total)) (basePrefix (pathFields host B)) value.second (value.pathChart host)

def chart (host : Host.{u}) : OverMap (basePrefix (fields host B)) (Map.identityMap B) :=
  join (formed := TypeForm.universeType (Γ := (initial B).total)) (basePrefix (secondFields host B)) value.first (value.secondChart host)

theorem chart_split (host : Host.{u}) :
    split (formed := TypeForm.universeType (Γ := (initial B).total)) (basePrefix (secondFields host B)) (value.chart host) =
      ⟨value.first, value.secondChart host⟩ :=
  split_join (basePrefix (secondFields host B)) value.first (value.secondChart host)

theorem secondChart_split (host : Host.{u}) :
    split (formed := TypeForm.universeType (Γ := (afterFirst B).total)) (basePrefix (pathFields host B)) (value.secondChart host) =
      ⟨value.second, value.pathChart host⟩ :=
  split_join (basePrefix (pathFields host B)) value.second (value.pathChart host)

theorem pathChart_split (host : Host.{u}) : split (formed := pathType B) (basePrefix (endFields host B)) (value.pathChart host) =
    ⟨value.path, value.endChart host⟩ :=
  split_join (basePrefix (endFields host B)) value.path (value.endChart host)

end Realization

private def firstGraph (field : IdentityField.{u}) :
    Graph (TypeForm.universeType (Γ := (initial field.base).total)) (Map.identityMap field.base) :=
  universeGraph (Map.identityMap field.base) (field.endpoint false).code

private def secondGraph (field : IdentityField.{u}) :
    Graph (TypeForm.universeType (Γ := (afterFirst field.base).total)) (firstGraph field).lift :=
  universeGraph (firstGraph field).lift (field.endpoint true).code

private def chosenLine (field : IdentityField.{u}) :
    MatchingLine (lowerEntry field.base).code (upperEntry field.base).code (secondGraph field).lift :=
  ⟨field.line, (lower_name (firstGraph field) (secondGraph field)).symm, (upper_name (firstGraph field) (secondGraph field)).symm⟩

/-- Any literal Russell line is interpreted by the actual accepted three-field declaration. -/
def realize (field : IdentityField.{u}) : Realization field.base :=
  ⟨firstGraph field, secondGraph field, (chosenLine field).graph⟩

theorem realize_identity (field : IdentityField.{u}) : (realize field).identity = field :=
  congrArg (IdentityField.mk field.base) (congrArg MatchingLine.line
    (codeIdentityLine_graph (lowerEntry field.base).code (upperEntry field.base).code (chosenLine field)))

end NativeFields

section ActualSteps

open SignatureKaposiKovacsSyntax (Host)
open SignatureKaposiKovacsLargeGuardedFields (universeName)
open SignatureNativeFieldCubes (Step CodeComparison readMap readMap_restrict)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureNativeAlgebraFieldMaps (CodeEntry)

variable {B : Context.{u}} {source target : Realization B} {sourceHost targetHost : Host.{u}} {rank : Nat}

abbrev LowerCube (source target : Realization B) (rank : Nat) :=
  At (source := ⟨B, universeName source.first⟩) (target := ⟨B, universeName target.first⟩) (Map.identityMap B) rank

abbrev UpperCube (source target : Realization B) (rank : Nat) :=
  At (source := ⟨B, universeName source.second⟩) (target := ⟨B, universeName target.second⟩) (Map.identityMap B) rank

abbrev PathSquare (source target : Realization B) (rank : Nat) :=
  Square (source := source.identity) (target := target.identity) (Map.identityMap B) rank

def emptyAt (B : Context.{u}) (rank : Nat) :
    Environment (first := initial B) (next := initial B) (Map.identityMap B) (Map.identityMap B) (Map.identityMap B) rank :=
  fun _ => none

def firstStep (cube : LowerCube source target rank) :
    Step (first := initial B) (next := initial B) (sourceHost := sourceHost) (targetHost := targetHost)
      (emptyAt B rank) .typeUniverse source.first target.first := .universe cube

def secondStep (first : LowerCube source target rank) (next : UpperCube source target rank) :
    Step (sourceHost := sourceHost) (targetHost := targetHost)
      (firstStep (sourceHost := sourceHost) (targetHost := targetHost) first).nextEnvironment .typeUniverse source.second target.second :=
  .universe next

def lowAnchor (cube : LowerCube source target rank) : Anchor (first := afterSecond B) (next := afterSecond B)
    source.second.lift target.second.lift (Map.identityMap B) rank 1 :=
  (Anchor.fresh (first := initial B) (next := initial B) source.first target.first cube).weaken source.second target.second

def highAnchor (cube : UpperCube source target rank) : Anchor (first := afterSecond B) (next := afterSecond B)
    source.second.lift target.second.lift (Map.identityMap B) rank 0 :=
  Anchor.fresh (first := afterFirst B) (next := afterFirst B) source.second target.second cube

def readLower (cube : LowerCube source target rank) :
    At (source := source.identity.endpoint false) (target := target.identity.endpoint false) (Map.identityMap B) rank :=
  readMap (lowAnchor cube) ((lowerEntry B).read sourceHost) ((lowerEntry B).read targetHost)

def readUpper (cube : UpperCube source target rank) :
    At (source := source.identity.endpoint true) (target := target.identity.endpoint true) (Map.identityMap B) rank :=
  readMap (highAnchor cube) ((upperEntry B).read sourceHost) ((upperEntry B).read targetHost)

private def retag {a a' b b' : Map B russellUniverse.{u}} (low : a = a') (high : b = b')
    (cube : At (source := ⟨B,a⟩) (target := ⟨B,b⟩) (Map.identityMap B) rank) :
    At (source := ⟨B,a'⟩) (target := ⟨B,b'⟩) (Map.identityMap B) rank := low ▸ high ▸ cube

private theorem retag_back {a a' b b' : Map B russellUniverse.{u}} (low : a = a') (high : b = b')
    (cube : At (source := ⟨B,a⟩) (target := ⟨B,b⟩) (Map.identityMap B) rank) :
    retag low.symm high.symm (retag low high cube) = cube := by
  cases low
  cases high
  rfl

private theorem retag_restrict {a a' b b' : Map B russellUniverse.{u}} (low : a = a') (high : b = b')
    (cube : At (source := ⟨B,a⟩) (target := ⟨B,b⟩) (Map.identityMap B) rank) {degree : Nat} (sub : CubeSub rank degree) :
    SignatureAlgebraMapCubes.restrict (retag low high cube) sub = retag low high (SignatureAlgebraMapCubes.restrict cube sub) := by
  cases low
  cases high
  rfl

abbrev Candidate (lower : LowerCube source target rank) (upper : UpperCube source target rank) :=
  CodeComparison (sourceHost := sourceHost) (targetHost := targetHost)
    (secondStep (sourceHost := sourceHost) (targetHost := targetHost) lower upper).nextEnvironment source.path target.path 1 0

/-- The first two checked native steps and the checked code comparison in their actual environment. -/
structure Selected (sourceHost targetHost : Host.{u}) (source target : Realization B) (rank : Nat) where
  lower : LowerCube source target rank
  upper : UpperCube source target rank
  path : Candidate (sourceHost := sourceHost) (targetHost := targetHost) lower upper

namespace Selected

variable (trace : Selected sourceHost targetHost source target rank)

def read : PathSquare source target rank := trace.path.square

theorem reads_lower : trace.read.lower = readLower (sourceHost := sourceHost) (targetHost := targetHost) trace.lower := by
  have actual : trace.path.low = lowAnchor trace.lower := Option.some.inj (trace.path.lowFound.symm.trans rfl)
  exact trace.path.atLow.trans (congrArg (fun anchor => readMap anchor ((lowerEntry B).read sourceHost) ((lowerEntry B).read targetHost)) actual)

theorem reads_upper : trace.read.upper = readUpper (sourceHost := sourceHost) (targetHost := targetHost) trace.upper := by
  have actual : trace.path.high = highAnchor trace.upper := Option.some.inj (trace.path.highFound.symm.trans rfl)
  exact trace.path.atHigh.trans (congrArg (fun anchor => readMap anchor ((upperEntry B).read sourceHost) ((upperEntry B).read targetHost)) actual)

/-- Install the whole square and both read maps at the original checked code references. -/
def write (cube : PathSquare source target rank) : Selected sourceHost targetHost source target rank := by
  let lower := retag source.lowerCode target.lowerCode cube.lower
  let upper := retag source.upperCode target.upperCode cube.upper
  exact ⟨lower, upper, ⟨lowAnchor lower, highAnchor upper, rfl, rfl,
    (lowerEntry B).read sourceHost, (lowerEntry B).read targetHost,
    (upperEntry B).read sourceHost, (upperEntry B).read targetHost, cube,
    (retag_back source.lowerCode target.lowerCode cube.lower).symm, (retag_back source.upperCode target.upperCode cube.upper).symm⟩⟩

theorem read_write (cube : PathSquare source target rank) :
    (write (sourceHost := sourceHost) (targetHost := targetHost) cube).read = cube := rfl

private theorem candidate_ext {lower : LowerCube source target rank} {upper : UpperCube source target rank}
    {first next : Candidate (sourceHost := sourceHost) (targetHost := targetHost) lower upper} (whole : first.square = next.square) :
    first = next := by
  have low := Option.some.inj (first.lowFound.symm.trans next.lowFound)
  have high := Option.some.inj (first.highFound.symm.trans next.highFound)
  cases first
  cases next
  cases low
  cases high
  cases whole
  rfl

private theorem ext {first next : Selected sourceHost targetHost source target rank}
    (low : first.lower = next.lower) (high : first.upper = next.upper) (whole : first.read = next.read) : first = next := by
  cases first
  cases next
  cases low
  cases high
  cases candidate_ext whole
  rfl

theorem write_read : write trace.read = trace := by
  apply ext
  · exact (congrArg (retag source.lowerCode target.lowerCode) trace.reads_lower).trans
      (retag_back source.lowerCode.symm target.lowerCode.symm trace.lower)
  · exact (congrArg (retag source.upperCode target.upperCode) trace.reads_upper).trans
      (retag_back source.upperCode.symm target.upperCode.symm trace.upper)
  · rfl

private theorem environment_restrict {degree : Nat} (lower : LowerCube source target rank) (upper : UpperCube source target rank)
    (sub : CubeSub rank degree) :
    ((secondStep (sourceHost := sourceHost) (targetHost := targetHost) lower upper).nextEnvironment.restrict sub) =
      (secondStep (sourceHost := sourceHost) (targetHost := targetHost) (SignatureAlgebraMapCubes.restrict lower sub)
        (SignatureAlgebraMapCubes.restrict upper sub)).nextEnvironment := by
  funext index
  cases index with
  | zero => rfl
  | succ previous => cases previous <;> rfl

private def transportComparison {degree : Nat} {before after : Environment (first := afterSecond B) (next := afterSecond B)
    source.second.lift target.second.lift (Map.identityMap B) degree} (same : before = after)
    (comparison : CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) before source.path target.path 1 0) :
    CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) after source.path target.path 1 0 := same ▸ comparison

def restrict {degree : Nat} (sub : CubeSub rank degree) : Selected sourceHost targetHost source target degree :=
  ⟨SignatureAlgebraMapCubes.restrict trace.lower sub, SignatureAlgebraMapCubes.restrict trace.upper sub,
    transportComparison (environment_restrict (sourceHost := sourceHost) (targetHost := targetHost) trace.lower trace.upper sub)
      (trace.path.restrict sub)⟩

private theorem square_transport {degree : Nat} {before after : Environment (first := afterSecond B) (next := afterSecond B)
    source.second.lift target.second.lift (Map.identityMap B) degree} (same : before = after)
    (comparison : CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) before source.path target.path 1 0) :
    (transportComparison same comparison).square = comparison.square := by
  cases same
  rfl

theorem read_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (trace.restrict sub).read = SignatureCodeIdentityMapCubes.restrict trace.read sub :=
  square_transport (environment_restrict (sourceHost := sourceHost) (targetHost := targetHost) trace.lower trace.upper sub)
    (trace.path.restrict sub)

private theorem injective : Function.Injective (read (sourceHost := sourceHost) (targetHost := targetHost)
    (source := source) (target := target) (rank := rank)) :=
  fun {first next} same => (write_read first).symm.trans ((congrArg write same).trans (write_read next))

def presheaf (sourceHost targetHost : Host.{u}) (source target : Realization B) : Presheaf.{u+2} where
  At := Selected sourceHost targetHost source target
  restrict point sub := point.restrict sub
  identity point := injective ((point.read_restrict CubeSub.identity).trans
    ((squares (source := source.identity) (target := target.identity) (Map.identityMap B)).identity point.read))
  compose point one two := injective (((point.restrict one).read_restrict two).trans
    ((congrArg (fun cube => SignatureCodeIdentityMapCubes.restrict cube two) (point.read_restrict one)).trans
      (((squares (source := source.identity) (target := target.identity) (Map.identityMap B)).compose point.read one two).trans
        (point.read_restrict (one.thenDo two)).symm)))
  congruent := by
    intro d e point one two same
    exact injective ((point.read_restrict one).trans
      (((squares (source := source.identity) (target := target.identity) (Map.identityMap B)).congruent point.read same).trans
        (point.read_restrict two).symm))

def iso (sourceHost targetHost : Host.{u}) (source target : Realization B) :
    Iso (presheaf sourceHost targetHost source target) (squares (source := source.identity) (target := target.identity) (Map.identityMap B)) where
  forward := ⟨fun point => read (source := source) (target := target) point, fun selected sub => (selected.read_restrict sub).symm⟩
  backward := ⟨fun square => write (source := source) (target := target) square, fun square sub => injective (((write square).read_restrict sub).trans
    ((congrArg (fun cube => SignatureCodeIdentityMapCubes.restrict cube sub) (read_write square)).trans
      (read_write _).symm))⟩
  backward_forward := write_read
  forward_backward point := read_write (sourceHost := sourceHost) (targetHost := targetHost) point

def pullbackIso (sourceHost targetHost : Host.{u}) (source target : Realization B) :
    Iso (presheaf sourceHost targetHost source target) (pullbackSpace (source := source.identity) (target := target.identity) (Map.identityMap B)) :=
  let selected := iso sourceHost targetHost source target
  let endpoints := squareIso (source := source.identity) (target := target.identity) (Map.identityMap B)
  ⟨selected.forward.thenMap endpoints.forward, endpoints.backward.thenMap selected.backward,
    fun point => (congrArg selected.backward.apply (endpoints.backward_forward (selected.forward.apply point))).trans
      (selected.backward_forward point),
    fun point => (congrArg endpoints.forward.apply (selected.forward_backward (endpoints.backward.apply point))).trans
      (endpoints.forward_backward point)⟩

end Selected
end ActualSteps

section Layers

open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureMixedDependentChoices (OverMap join split split_join)
open SignatureNativeFieldCubes (Step Trace)
open SignatureNativeFieldAnchors (Environment)

variable {B : Context.{u}} {L R : Scope.{u}} {leftHost rightHost : Host.{u}}
  {raw : RawType} {rest : RawSignature} {l : TypeForm L.total} {r : TypeForm R.total}
  {leftRead : RawType.Derives leftHost L raw l} {rightRead : RawType.Derives rightHost R raw r}
  {leftFields : Fields leftHost (L.bind l) rest} {rightFields : Fields rightHost (R.bind r) rest}
  {p : Map B L.total} {q : Map B R.total} {rank : Nat} {environment : Environment p q (Map.identityMap B) rank}

private abbrev Layer (left : (graph : Graph l p) × OverMap (basePrefix leftFields) graph.lift)
    (right : (graph : Graph r q) × OverMap (basePrefix rightFields) graph.lift) :=
  (head : Step (sourceHost := leftHost) (targetHost := rightHost) environment raw left.1 right.1) ×
    Trace leftFields rightFields left.2 right.2 head.nextEnvironment

private def splitLayer {left : OverMap (basePrefix (.extend l leftRead leftFields)) p}
    {right : OverMap (basePrefix (.extend r rightRead rightFields)) q}
    (trace : Trace (.extend l leftRead leftFields) (.extend r rightRead rightFields) left right environment) :
    Layer (environment := environment) (raw := raw) (split (basePrefix leftFields) left) (split (basePrefix rightFields) right) := by
  cases trace with
  | extend head tail => exact ⟨head, tail⟩

private def joinLayer {left : OverMap (basePrefix (.extend l leftRead leftFields)) p}
    {right : OverMap (basePrefix (.extend r rightRead rightFields)) q}
    (data : Layer (environment := environment) (raw := raw) (split (basePrefix leftFields) left) (split (basePrefix rightFields) right)) :
    Trace (.extend l leftRead leftFields) (.extend r rightRead rightFields) left right environment := .extend data.1 data.2

variable (left : (graph : Graph l p) × OverMap (basePrefix leftFields) graph.lift)
  (right : (graph : Graph r q) × OverMap (basePrefix rightFields) graph.lift)

private abbrev Joined (leftRead : RawType.Derives leftHost L raw l) (rightRead : RawType.Derives rightHost R raw r)
    (left : (graph : Graph l p) × OverMap (basePrefix leftFields) graph.lift)
    (right : (graph : Graph r q) × OverMap (basePrefix rightFields) graph.lift) :=
  Trace (.extend l leftRead leftFields) (.extend r rightRead rightFields)
    (join (basePrefix leftFields) left.1 left.2) (join (basePrefix rightFields) right.1 right.2) environment

private def moveLayer {left' : (graph : Graph l p) × OverMap (basePrefix leftFields) graph.lift}
    {right' : (graph : Graph r q) × OverMap (basePrefix rightFields) graph.lift}
    (first : left = left') (next : right = right') (data : Layer (environment := environment) (raw := raw) left right) :
    Layer (environment := environment) (raw := raw) left' right' := first ▸ next ▸ data

private theorem moveLayer_back {left' : (graph : Graph l p) × OverMap (basePrefix leftFields) graph.lift}
    {right' : (graph : Graph r q) × OverMap (basePrefix rightFields) graph.lift}
    (first : left = left') (next : right = right') (data : Layer (environment := environment) (raw := raw) left right) :
    moveLayer left' right' first.symm next.symm (moveLayer left right first next data) = data := by
  cases first
  cases next
  rfl

private def packLayer (leftRead : RawType.Derives leftHost L raw l) (rightRead : RawType.Derives rightHost R raw r)
    (data : Layer (environment := environment) (raw := raw) left right) : Joined (environment := environment) leftRead rightRead left right :=
  joinLayer (moveLayer left right (split_join (basePrefix leftFields) left.1 left.2).symm
    (split_join (basePrefix rightFields) right.1 right.2).symm data)

private def unpackLayer (trace : Joined (environment := environment) leftRead rightRead left right) :
    Layer (environment := environment) (raw := raw) left right :=
  moveLayer _ _ (split_join (basePrefix leftFields) left.1 left.2) (split_join (basePrefix rightFields) right.1 right.2)
    (splitLayer trace)

private theorem unpack_packLayer (data : Layer (environment := environment) (raw := raw) left right) :
    unpackLayer left right (packLayer left right leftRead rightRead data) = data :=
  moveLayer_back left right (split_join (basePrefix leftFields) left.1 left.2).symm
    (split_join (basePrefix rightFields) right.1 right.2).symm data

private theorem pack_unpackLayer (trace : Joined (environment := environment) leftRead rightRead left right) :
    packLayer left right leftRead rightRead (unpackLayer left right trace) = trace := by
  unfold packLayer unpackLayer
  rw (config := {transparency := .default}) [moveLayer_back]
  cases trace
  rfl

private def limitLayer (data : Layer (environment := environment) (raw := raw) left right)
    {degree : Nat} (sub : CubeSub rank degree) : Layer (environment := environment.restrict sub) (raw := raw) left right :=
  ⟨data.1.restrict sub, (data.1.nextEnvironment_restrict sub).symm ▸ data.2.restrict sub⟩

private theorem moveLayer_limit {left' : (graph : Graph l p) × OverMap (basePrefix leftFields) graph.lift}
    {right' : (graph : Graph r q) × OverMap (basePrefix rightFields) graph.lift}
    (first : left = left') (next : right = right') (data : Layer (environment := environment) (raw := raw) left right)
    {degree : Nat} (sub : CubeSub rank degree) :
    limitLayer left' right' (moveLayer left right first next data) sub =
      moveLayer left right first next (limitLayer left right data sub) := by
  cases first
  cases next
  rfl

private theorem packLayer_restrict (data : Layer (environment := environment) (raw := raw) left right)
    {degree : Nat} (sub : CubeSub rank degree) :
    (packLayer left right leftRead rightRead data).restrict sub = packLayer left right leftRead rightRead (limitLayer left right data sub) := by
  unfold packLayer
  let install := joinLayer (leftRead := leftRead) (rightRead := rightRead) (environment := environment.restrict sub)
    (leftFields := leftFields) (rightFields := rightFields)
    (left := join (basePrefix leftFields) left.1 left.2) (right := join (basePrefix rightFields) right.1 right.2)
  exact congrArg install (moveLayer_limit left right (split_join (basePrefix leftFields) left.1 left.2).symm
    (split_join (basePrefix rightFields) right.1 right.2).symm data sub)

private theorem packLayer_congr {env' : Environment p q (Map.identityMap B) rank}
    {first : Layer (environment := environment) (raw := raw) left right} {next : Layer (environment := env') (raw := raw) left right}
    (same : environment = env') (head : HEq first.1 next.1) (tail : HEq first.2 next.2) :
    HEq (packLayer left right leftRead rightRead first) (packLayer left right leftRead rightRead next) := by
  cases same
  rcases first with ⟨leftHead, leftTail⟩
  rcases next with ⟨nextHead, nextTail⟩
  cases head
  cases tail
  rfl

end Layers

section WholeTrace

open SignatureKaposiKovacsSyntax (Host RawType)
open SignatureNativeFieldCubes (Trace Step)

variable {B : Context.{u}} {source target : Realization B} {sourceHost targetHost : Host.{u}} {rank : Nat}

abbrev NativeTrace (sourceHost targetHost : Host.{u}) (source target : Realization B) (rank : Nat) :=
  Trace (fields sourceHost B) (fields targetHost B) (source.chart sourceHost) (target.chart targetHost) (emptyAt B rank)

set_option hygiene false in
local notation "FirstLeft" => ⟨source.first, source.secondChart sourceHost⟩
set_option hygiene false in
local notation "FirstRight" => ⟨target.first, target.secondChart targetHost⟩
set_option hygiene false in
local notation "SecondLeft" => ⟨source.second, source.pathChart sourceHost⟩
set_option hygiene false in
local notation "SecondRight" => ⟨target.second, target.pathChart targetHost⟩
set_option hygiene false in
local notation "PathLeft" => ⟨source.path, source.endChart sourceHost⟩
set_option hygiene false in
local notation "PathRight" => ⟨target.path, target.endChart targetHost⟩

/-- Install the three steps at their exact checked locations in the full original native trace. -/
def writeTrace (value : Selected sourceHost targetHost source target rank) : NativeTrace sourceHost targetHost source target rank :=
  packLayer (FirstLeft) (FirstRight) (RawType.Derives.typeUniverse (initial B)) (RawType.Derives.typeUniverse (initial B))
    ⟨firstStep value.lower, packLayer (SecondLeft) (SecondRight) (RawType.Derives.typeUniverse (afterFirst B))
      (RawType.Derives.typeUniverse (afterFirst B))
      ⟨secondStep value.lower value.upper, packLayer (PathLeft) (PathRight) (pathChecks sourceHost B) (pathChecks targetHost B)
        ⟨.codeIdentity value.path, .empty _ _ _⟩⟩⟩

def readTrace (trace : NativeTrace sourceHost targetHost source target rank) : Selected sourceHost targetHost source target rank := by
  rcases unpackLayer (FirstLeft) (FirstRight) trace with ⟨first, tail⟩
  cases first with
  | «universe» lower =>
    rcases unpackLayer (SecondLeft) (SecondRight) tail with ⟨next, later⟩
    cases next with
    | «universe» upper =>
      rcases unpackLayer (PathLeft) (PathRight) later with ⟨last, _⟩
      cases last with
      | codeIdentity path => exact ⟨lower, upper, path⟩

theorem read_writeTrace (value : Selected sourceHost targetHost source target rank) : readTrace (writeTrace value) = value := by
  unfold readTrace writeTrace
  rw (config := {transparency := .default}) [unpack_packLayer]
  dsimp only [firstStep]
  rw (config := {transparency := .default}) [unpack_packLayer]
  dsimp only [secondStep]
  rw (config := {transparency := .default}) [unpack_packLayer]
  rfl

theorem write_readTrace (trace : NativeTrace sourceHost targetHost source target rank) : writeTrace (readTrace trace) = trace := by
  unfold readTrace
  have original := pack_unpackLayer (FirstLeft) (FirstRight) trace
  generalize unpackLayer (FirstLeft) (FirstRight) trace = first at original ⊢
  rcases first with ⟨head, tail⟩
  cases head with
  | «universe» lower =>
    dsimp only at original ⊢
    have middle := pack_unpackLayer (SecondLeft) (SecondRight) tail
    generalize unpackLayer (SecondLeft) (SecondRight) tail = second at middle ⊢
    rcases second with ⟨head, later⟩
    cases head with
    | «universe» upper =>
      dsimp only at middle ⊢
      have final := pack_unpackLayer (PathLeft) (PathRight) later
      generalize unpackLayer (PathLeft) (PathRight) later = third at final ⊢
      rcases third with ⟨head, stop⟩
      cases head with
      | codeIdentity comparison =>
        cases stop
        unfold writeTrace
        rw (config := {transparency := .default}) [final, middle, original]

theorem writeTrace_restrict (value : Selected sourceHost targetHost source target rank) {degree : Nat} (sub : CubeSub rank degree) :
    (writeTrace value).restrict sub = writeTrace (value.restrict sub) := by
  let first := firstStep (sourceHost := sourceHost) (targetHost := targetHost) value.lower
  let second := secondStep (sourceHost := sourceHost) (targetHost := targetHost) value.lower value.upper
  let third := Step.codeIdentity value.path
  have firstEnv : first.nextEnvironment.restrict sub =
      (firstStep (sourceHost := sourceHost) (targetHost := targetHost) (value.restrict sub).lower).nextEnvironment := by
    funext index
    cases index <;> rfl
  have secondEnv := Selected.environment_restrict (sourceHost := sourceHost) (targetHost := targetHost) value.lower value.upper sub
  unfold writeTrace
  rw (config := {transparency := .default}) [packLayer_restrict]
  apply eq_of_heq
  refine packLayer_congr (FirstLeft) (FirstRight) rfl (HEq.rfl) ?_
  refine (Trace.transport_heq _ (first.nextEnvironment_restrict sub).symm).trans ?_
  rw (config := {transparency := .default}) [packLayer_restrict]
  refine packLayer_congr (SecondLeft) (SecondRight) firstEnv (Step.universe_congr firstEnv rfl) ?_
  refine (Trace.transport_heq _ (second.nextEnvironment_restrict sub).symm).trans ?_
  rw (config := {transparency := .default}) [packLayer_restrict]
  refine packLayer_congr (PathLeft) (PathRight) secondEnv (Step.code_congr secondEnv (value.read_restrict sub).symm) ?_
  refine (Trace.transport_heq _ (third.nextEnvironment_restrict sub).symm).trans ?_
  exact Trace.empty_congr (source.endChart sourceHost) (target.endChart targetHost)
    ((second.nextEnvironment.restrict_extend source.path target.path none sub).trans
      (congrArg (fun environment => environment.extend source.path target.path none) secondEnv))

abbrev nativeSpace (sourceHost targetHost : Host.{u}) (source target : Realization B) :=
  SignatureNativeFieldCubes.tracesOver (source.chart sourceHost) (target.chart targetHost) (Map.identityMap B) (fun _ => none)

def attach (value : Selected sourceHost targetHost source target rank) : (nativeSpace sourceHost targetHost source target).At rank :=
  ⟨⟨emptyAt B rank, writeTrace value⟩, rfl⟩

def detach (value : (nativeSpace sourceHost targetHost source target).At rank) : Selected sourceHost targetHost source target rank :=
  readTrace (cast (congrArg (fun environment =>
    Trace (fields sourceHost B) (fields targetHost B) (source.chart sourceHost) (target.chart targetHost) environment) value.property)
    value.val.2)

theorem detach_attach (value : Selected sourceHost targetHost source target rank) : detach (attach value) = value :=
  read_writeTrace value

theorem attach_detach (value : (nativeSpace sourceHost targetHost source target).At rank) : attach (detach value) = value := by
  obtain ⟨⟨environment, trace⟩, same⟩ := value
  cases same
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (write_readTrace trace)))

theorem attach_restrict (value : Selected sourceHost targetHost source target rank) {degree : Nat} (sub : CubeSub rank degree) :
    (nativeSpace sourceHost targetHost source target).restrict (attach value) sub = attach (value.restrict sub) :=
  Subtype.ext (Sigma.ext rfl (heq_of_eq (writeTrace_restrict value sub)))

theorem detach_restrict (value : (nativeSpace sourceHost targetHost source target).At rank) {degree : Nat} (sub : CubeSub rank degree) :
    detach ((nativeSpace sourceHost targetHost source target).restrict value sub) = (detach value).restrict sub := by
  let left := detach ((nativeSpace sourceHost targetHost source target).restrict value sub)
  let right := (detach value).restrict sub
  have same : attach left = attach right := (attach_detach _).trans
    ((congrArg (fun cube => (nativeSpace sourceHost targetHost source target).restrict cube sub) (attach_detach value).symm).trans
      (attach_restrict (detach value) sub))
  exact (detach_attach left).symm.trans ((congrArg detach same).trans (detach_attach right))

/-- The original checked recursive trace, with fixed empty incoming anchors, has exactly the
    full literal mapping-path pullback as its cubical presheaf of comparisons. -/
def traceIso (sourceHost targetHost : Host.{u}) (source target : Realization B) :
    Iso (nativeSpace sourceHost targetHost source target)
      (pullbackSpace (source := source.identity) (target := target.identity) (Map.identityMap B)) :=
  let selected := Selected.pullbackIso sourceHost targetHost source target
  let readModel : Map (nativeSpace sourceHost targetHost source target) (Selected.presheaf sourceHost targetHost source target) :=
    ⟨detach, fun value sub => (detach_restrict value sub).symm⟩
  let nameModel : Map (Selected.presheaf sourceHost targetHost source target) (nativeSpace sourceHost targetHost source target) :=
    ⟨attach, fun value sub => attach_restrict value sub⟩
  ⟨readModel.thenMap selected.forward, selected.backward.thenMap nameModel,
    fun value => (congrArg attach (selected.backward_forward (detach value))).trans (attach_detach value),
    fun value => (congrArg selected.forward.apply (detach_attach (selected.backward.apply value))).trans
      (selected.forward_backward value)⟩

end WholeTrace

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineTraceMaps
