import SyntacticCwFHammockMovingSixColumns

namespace SyntacticCwF.Hammock.AmbientSixColumns

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open SixColumnDiagrams (Row Move)
open MovingSixColumns (Position marks node)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M : Marking C) (K : Marking J) (A E : Functor J C)
private abbrev Vd := marks (J := J) V
private abbrev Md := marks (J := J) M

abbrev Shapes := SixColumnDiagrams.markedCategory (Vd (J := J) V) A E (Md (J := J) M)

/-- Retain parameter mark preservation at each original moving slot.
    In the phase direction only the ambient marking is required. -/
structure RowReady where
  row : (Shapes V M A E).Obj
  keeps : ∀ (s : Position) {i j}, (f : J.Hom i j) → K.weak f → M.weak ((node V s row).map f)

def category : SortCategory.{u,u} where
  Obj := RowReady V M K A E
  Hom a b := (Shapes V M A E).Hom a.row b.row
  id a := (Shapes V M A E).id a.row
  thenDo := (Shapes V M A E).thenDo
  id_then f := (Shapes V M A E).id_then f
  then_id f := (Shapes V M A E).then_id f
  assoc f g h := (Shapes V M A E).assoc f g h

def scope {n : Nat} (phase : Nerve.Simplex (Shapes V M A E) n)
    (ready : ∀ i (s : Position) {j k}, (f : J.Hom j k) → K.weak f → M.weak ((node V s (phase.obj i)).map f)) :
    Nerve.Simplex (category V M K A E) n where
  obj i := ⟨phase.obj i, ready i⟩
  map f := phase.map f
  map_id := phase.map_id
  map_comp := phase.map_comp

variable (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)

private def widened (r : (Shapes V M A E).Obj) : Row (Md (J := J) M) A E :=
  ⟨r.first, r.firstSeam, r.second, r.secondSeam, r.third,
    r.before, r.across, r.next, r.onward, r.last, r.after,
    fun i => keep _ (r.beforeMarked i), fun i => keep _ (r.nextMarked i), fun i => keep _ (r.lastMarked i)⟩

def forgetStrong : Functor (category V M K A E) (SixColumnDiagrams.category (Md (J := J) M) A E) where
  obj r := widened V M A E keep r.row
  map f := ⟨f.val.first, f.val.firstSeam, f.val.second, f.val.secondSeam, f.val.third,
    f.val.before, f.val.across, f.val.next, f.val.onward, f.val.last, f.val.after⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem preservesPhase {r s : (category V M K A E).Obj} (f : (category V M K A E).Hom r s) :
    SixColumnDiagrams.Marked (Md (J := J) M) A E (Md (J := J) M) ((forgetStrong V M K A E keep).map f) :=
  ⟨f.property.first, f.property.firstSeam, f.property.second, f.property.secondSeam, f.property.third⟩

theorem preservesRows (r : (category V M K A E).Obj) (s : Position) {j k : J.Obj} (f : J.Hom j k) (h : K.weak f) :
    M.weak ((node M s ((forgetStrong V M K A E keep).obj r)).map f) := by
  cases s with
  | first => exact r.keeps .first f h
  | firstSeam => exact r.keeps .firstSeam f h
  | second => exact r.keeps .second f h
  | secondSeam => exact r.keeps .secondSeam f h
  | third => exact r.keeps .third f h

variable (markA : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (A.map f))
  (markE : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (E.map f))

variable {n : Nat} (old : Column K n) (phase : Nerve.Simplex (category V M K A E) n)

/-- Render the same six columns after using the ambient marking in
    the phase direction. The underlying original backward legs are
    retained verbatim. -/
def word : Word (Column.marking M n) (Column.mapColumn M A markA old) (Column.mapColumn M E markE old) :=
  MovingSixColumns.word M M K (forgetStrong V M K A E keep) (fun _ h => h)
    (preservesPhase V M K A E keep) (preservesRows V M K A E keep) markA markE old phase

theorem word_strong : HorizontalReplacement.strongBackwards M (V := V.weak) (word V M K A E keep markA markE old phase) :=
  ⟨fun i => (phase.obj i).row.beforeMarked (old.diagram.obj i),
    ⟨fun i => (phase.obj i).row.nextMarked (old.diagram.obj i),
      ⟨fun i => (phase.obj i).row.lastMarked (old.diagram.obj i), trivial⟩⟩⟩

theorem word_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) :
    (word V M K A E keep markA markE old phase).map (Column.marking M m)
      (Column.restrictFunctor M shape) (fun _ h => Column.restrict_marked shape h) =
    word V M K A E keep markA markE (old.restrict shape) (Nerve.restrict phase shape) := rfl

variable (X Y : C.Obj)
open MovingRoofComparisons (contexts framedWord framedStrong framed_restrict)

/-- The actual simultaneous diagonal evaluation under ambient phase
    marking and independently strong horizontal labels. -/
def framed : Simplicial.Map (simplicialProduct (contexts V A E K M markA markE X Y)
    (Simplicial.nerve (category V M K A E))) (HorizontalReplacement.horizontalSubcomplex M V X Y).domain where
  apply x :=
    let w := word V M K A E keep markA markE x.1.core x.2
    ⟨Word.reduce (framedWord V A E K M markA markE X Y x.1 w),
      HorizontalReplacement.reduce_strong M V _ (framedStrong V A E K M markA markE X Y x.1
        (word_strong V M K A E keep markA markE x.1.core x.2))⟩
  natural shape x := Subtype.ext <| by
    let w := word V M K A E keep markA markE x.1.core x.2
    exact (congrArg Word.reduce (framed_restrict V A E K M markA markE X Y shape x.1 w)).symm.trans
      (restrict_word M shape (framedWord V A E K M markA markE X Y x.1 w)).symm

end
end SyntacticCwF.Hammock.AmbientSixColumns
