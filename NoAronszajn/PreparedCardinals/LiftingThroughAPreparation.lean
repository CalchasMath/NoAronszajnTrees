module

public import NoAronszajn.MitchellForcing.ReflectedPosets
public import NoAronszajn.PreparedCardinals.PreparationOfACardinal

/-!
# Lifting an embedding through a preparation

Let j be an elementary embedding with critical point ξ which is given by a normal fine measure in
the ground model. Let P be a small partial ordering, let L be the preparation of ξ over P, and let T
be a name over P ∗ L for a partial ordering which is forced to be <ξ-directed closed. The reader
should think of T as the forcing which comes next after the preparation. In this chapter we show
that j lifts to the extension by P ∗ L ∗ T, and we describe the forcing which adds the lifting.

Recall how this is done, following Hamkins. The partial ordering j(P ∗ L) begins with P ∗ L. At the
stage ξ it has a lottery, and if this lottery has enough options, then T is one of them. After that
there are only stages beyond ξ. So a generic filter for j(P ∗ L) can contain a generic filter G for
P ∗ L ∗ T. The image of the part of G which belongs to T is directed and small, and hence it has a
lower bound in j(T), a master condition. It follows that j lifts, and the lifting exists after we
have forced with what is left of j(P ∗ L ∗ T) below the master condition.

**The idea.** We say all this in the ground model, at the single points z of the set on which the
measure lives. With z there comes a stage c of the preparation, which represents ξ, and a set of
fewer than ξ elements of T, which we call the known ones. It represents the set of all j(x), where x
belongs to T. For almost every z the restriction of T to the known elements is an option of the
lottery at c. This is where we need a Menas function, since the options have to be large enough.

A condition (d,x) of P ∗ L ∗ T is seen at z if d is trivial from c on, and if x is known. We put x
into the lottery at c, and we get a condition of P ∗ L with places up to c, which we call the image
of (d,x). Now the point is that the conditions which are seen at z are compared in the same way as
their images, and that everything below an image is equivalent to an image. So a generic filter for
the places up to c which chooses our option is nothing else but a generic filter for the conditions
which are seen at z.

What is left of j(P ∗ L ∗ T)? There are the stages beyond c, and the elements of T below the master
condition. But there are also new Cohen subsets of b, and they are a nuisance. For b is much smaller
than ξ, and we want a tail which is <ξ-directed closed. We cannot simply take the new Cohen subsets
out as a factor, because the later stages of the lottery are defined over them. The way out is to
compare the conditions at the stages beyond c uniformly, that is, for all Cohen conditions at the
same time. The Cohen conditions themselves depend only on P, and so we may leave them beside the
tail.

Thus an element of the tail is a function p on Z, where p(z) consists of a condition for the stages
beyond c and of an element of T below the master condition. A condition k of P ∗ L ∗ T forces that p
extends q if for almost every z this is forced by the images of all extensions of k which are seen
at z. This is an ultraproduct in the sense of MitchellForcing/ReflectedPosets. For every κ < ξ and
almost every z the stages beyond c are directed closed for families of size κ, and so the tail is
forced to be <ξ-directed closed.

The upshot is `PartialMemory.Preparation.exists_lifting`: the lifting exists in the extension by the
tail and by new Cohen subsets of b. All measures belong to the ground model. In particular we do not
claim that ξ remains supercompact in any extension.

## Main definitions

* `PartialMemory.Preparation.Point`: a stage c with a set of known elements of T, such that the
  restriction of T to this set is an option of the lottery at c.
* `PartialMemory.Preparation.Point.seen`, `PartialMemory.Preparation.Point.image`: the conditions
  which are seen at a point, and their images.
* `PartialMemory.Preparation.Point.rest`: what comes after the stage c, where the Cohen conditions
  are left out.
* `PartialMemory.Preparation.tailData`: the tail, as an ultraproduct.
* `PartialMemory.Preparation.lifting`: the lifting of the embedding.

## Main results

* `PartialMemory.Preparation.exists_points`: there is a measure with a point for almost every z.
* `PartialMemory.Preparation.Point.exists_master`: the master condition.
* `PartialMemory.Preparation.tailData_directedClosed`: the tail is forced to be <ξ-directed closed.
* `PartialMemory.Preparation.exists_lifting`: the embedding lifts.
-/

@[expose] public section

open Cardinal Set TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty.PartialMemory.Preparation
open Posets Iterations CohenByNames UniformIteration LaterName
variable {N : Preparation.{u}} {P : Type u} [Preorder P] [OrderTop P] {X : Type u}

/-! ### The points of a measure

We define the points, and we find a measure with a point for almost every z. It is the measure which
belongs to the function f of the preparation and to the set of all elements of T, together with a
further set E. This set is needed when the same measure has to serve another purpose.
-/

variable (P) in
/-- The iteration on the places which belong to ordinals less than c, as an initial part. -/
abbrev initialPart (c : Idx N.ξ) :
    InitialPart (N.iteration.On P (N.before c)) (N.iteration.On P univ) :=
  part (isClosed_before c) (subset_univ _)

/-- A condition belongs to this initial part if it is trivial at all places from c on. -/
theorem mem_trivialOutside {c : Idx N.ξ} {p : N.iteration.On P univ} :
    p ∈ (initialPart P c).trivialOutside ↔ ∀ x ∉ N.before c, p.2 x = (N.iteration.Q x).largest :=
  InitialPart.in_range.trans (restrict_restrict_eq_iff (subset_univ _))

/-- A stage c and a set of fewer than ξ elements of T, such that the restriction of T to this set is
an option of the lottery at c. -/
structure Point (T : PosetName (N.iteration.On P univ) X) where
  c : Idx N.ξ
  isStage : N.IsStage c
  /-- The elements of T which are known at this point. -/
  known : Set X
  few : #known < N.ξ
  reflects : T.ReflectsComparison (initialPart P c).trivialOutside known
  code : known → (N.iteration.Q (.stage c isStage)).Condition
  isOption : IsOption (N.iteration.iterand P (.stage c isStage))
    (T.restriction (initialPart P c) known reflects) code

/-- Let the function f of the preparation anticipate all sets of size less than χ, where χ is a
strong limit cardinal, and let T and E have fewer than χ elements, where T is forced to be
<ξ-directed closed. Then there are a measure which anticipates E, and points w(z), such that the
measure is fine and normal for the ordinals below the stages of w(z) and for the sets of elements
which are known. -/
theorem exists_points (few : #P < N.a) {χ : Cardinal.{u}} (lim : χ.IsStrongLimit)
    (super : N.f.AnticipatesBelow χ) {E : Type u} {T : PosetName (N.iteration.On P univ) X}
    (closed : T.IsDirectedClosed N.ξ) (sX : #X < χ) (sE : #E < χ) :
    ∃ (Z : Type u) (U : Measure N.ξ Z) (pt : Z → Idx N.ξ) (tr : Z → Set E),
      Anticipates U N.f E pt tr ∧ ∃ w : Z → Point T,
        IsNormalFineFor U (fun z ↦ Iio (w z).c) ∧ IsNormalFineFor U fun z ↦ (w z).known := by
  obtain ⟨Z, U, a, c, points, normal, size⟩ := super (X ⊕ E) (by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt lim.aleph0_le sX sE)
  have known := normal.narrow _ (Sum.inl_injective (α := X) (β := E))
  refine ⟨Z, U, a, fun z ↦ Sum.inr ⁻¹' c z, ⟨points, normal.narrow _ Sum.inr_injective, fun z ↦
    (mk_preimage_of_injective _ _ Sum.inr_injective).trans (size z)⟩, ?_⟩
  -- For almost every z the ordinal a(z) is a stage, and the restriction of T to the set which
  -- belongs to z is forced to be <a(z)-directed closed. So it is an option.
  obtain ⟨x, hx⟩ := exists_le_card_Iio N.below
  choose g hg using fun y : Idx N.ξ ↦ exists_le_card_Iio
    (lotteryCodes_lt N.high (mk_predecessors_lt _ y) (offered_lt y))
  have h : ∀ᶠ z in U, ∃ w : Point T, w.c = a z ∧ w.known = Sum.inl ⁻¹' c z := by
    filter_upwards [points.isInaccessible N.high, points.fine x, points.operation points g,
      restriction_directedClosed T points (e := fun z ↦ initialPart P (a z))
        ((conditions_normal few points).congr (.of_forall fun z ↦ Set.ext fun p ↦
          mem_trivialOutside.symm)) known N.high.pos closed] with z ⟨i, card⟩ l cl ⟨d, h⟩
    have s : N.IsStage (a z) := ⟨i, hx.trans_lt (card x l), card _, fun {y} l ↦
      (hg y).trans_lt (card _ (cl y l))⟩
    have size : #(Sum.inl ⁻¹' c z : Set X) ≤ N.f.bound (a z) :=
      (mk_preimage_of_injective _ _ Sum.inl_injective).trans (size z)
    obtain ⟨code, o⟩ := exists_isOption (B := N.Offered (a z)) (s.card_memory_le few) h
      (size.trans (by rw [mk_option, mk_ord_toType]; exact self_le_add_right _ _))
    exact ⟨⟨a z, s, _, size.trans_lt (N.f.lt _), d, code,
      iterand_stage few s ▸ o⟩, rfl, rfl⟩
  have _ : Nonempty (Point T) := ⟨h.exists.choose_spec.choose⟩
  obtain ⟨w, hw⟩ := h.choice
  exact ⟨w, points.congr (hw.mono fun z h ↦ by rw [h.1]), known.congr (hw.mono fun z h ↦ h.2.symm)⟩

/-! ### What is seen at a point

We fix a point w with the stage c, and we compare the conditions which are seen at w with their
images. Then we find the master condition. It is a lower bound of all known elements of T which have
been put into the lottery. They are forced to be directed, for if a condition b puts x and x' into
the lottery at c, then the value of b at c is equivalent to the image of a single element y, which
extends both of them.
-/

namespace Point
variable {T : PosetName (N.iteration.On P univ) X} (w : Point T)

/-- The stage which belongs to the point. -/
abbrev place : N.Place := .stage w.c w.isStage

/-- The stage and all places which belong to smaller ordinals. -/
def upTo : Set N.Place := insert w.place (N.before w.c)

/-- The remaining places: the stages beyond c. -/
def beyond : Set N.Place := univ \ (w.upTo ∪ N.cohenSet)

/-- This set is closed. -/
theorem isClosed_upTo : N.iteration.IsClosed w.upTo := by
  rintro x (rfl | hx)
  · exact subset_insert _ _
  exact (isClosed_before _ x hx).trans (subset_insert _ _)

/-- It remains closed if we add the Cohen places. -/
theorem isClosed_union : N.iteration.IsClosed (w.upTo ∪ N.cohenSet)
  | x, .inl h => (w.isClosed_upTo x h).trans subset_union_left
  | x, .inr h => (isClosed_cohenSet x h).trans subset_union_right

/-- The iteration up to c is the two-step iteration of the iteration below c and the lottery. -/
def step : N.iteration.On P w.upTo ≃o (N.iteration.iterand P w.place).TwoStep :=
  UniformIteration.step fun {_} ↦ mem_insert_iff

/-- The restriction of T, as a name over the iteration below c. -/
abbrev part : PosetName (N.iteration.On P (N.before w.c)) w.known :=
  T.restriction (initialPart P w.c) w.known w.reflects

/-- The conditions of the iteration with T which are seen at the point: the element of T is known,
and the first coordinate is trivial from c on. -/
def seen (l : w.part.TwoStep) : T.TwoStep := ((initialPart P w.c).put l.1, l.2.val)

/-- The image of such a condition in the iteration up to c: its element of T is put into the
lottery. -/
def image (l : w.part.TwoStep) : N.iteration.On P w.upTo := w.step.symm (l.1, w.code l.2)

variable {w} {l l' : w.part.TwoStep} {b : N.iteration.On P univ} {s : N.iteration.On P w.upTo}

/-- Conditions which are seen at the point are compared as in the two-step iteration of the
iteration below c and the restriction of T. -/
theorem seen_le_iff : w.seen l ≤ w.seen l' ↔ l ≤ l' := and_congr_left'
  (initialPart P w.c).put_le

/-- The same is true for their images, because the restriction of T is an option of the lottery. -/
theorem image_le_iff : w.image l ≤ w.image l' ↔ l ≤ l' :=
  w.step.symm.le_iff_le.trans (and_congr_right fun _ ↦ w.isOption.le_iff)

/-- Everything below an image is equivalent to an image. -/
theorem exists_image (h : s ≤ w.image l) : ∃ l' ≤ l, s ≤ w.image l' ∧ w.image l' ≤ s := by
  have h := w.step.le_symm_apply.mp h
  obtain ⟨x, a, b⟩ := w.isOption.below h.2
  exact ⟨((w.step s).1, x), ⟨h.1, w.isOption.le_iff.mp (PosetName.trans _ b h.2)⟩,
    w.step.le_symm_apply.mpr ⟨le_rfl, a⟩, w.step.symm_apply_le.mpr ⟨le_rfl, b⟩⟩

/-- If b lies below the image of a condition, then b extends the first coordinate of this condition.
-/
theorem le_seen (h : b.restrict w.upTo ≤ w.image l) : b ≤ (w.seen l).1 := by
  have h := (w.step.le_symm_apply.mp h).1
  have e : (w.step (b.restrict w.upTo)).1 = b.restrict (N.before w.c) :=
    restrict_restrict (subset_insert _ _) b
  exact ((initialPart P w.c).above b).trans ((initialPart P w.c).mono (e.ge.trans h))

/-- The master condition: an element m of T such that every b which lies below the image of a
condition (d,x) forces that m extends x. -/
theorem exists_master (closed : T.IsDirectedClosed N.ξ) :
    ∃ m, ∀ b l, b.restrict w.upTo ≤ w.image l → T.le b m l.2.val := by
  obtain ⟨m, hm⟩ := closed w.known w.few Subtype.val
    (fun x b ↦ ∃ d, b.restrict w.upTo ≤ w.image (d, x))
    (fun x _ _ l ⟨d, h⟩ ↦ ⟨d, (restrict_mono w.isClosed_upTo l).trans h⟩) (by
      rintro b x x' ⟨d, h⟩ ⟨d', h'⟩
      obtain ⟨l, hl, a, a'⟩ := exists_image h
      have hl' := image_le_iff.mp (a'.trans h')
      exact ⟨b, le_rfl, l.2, ⟨l.1, a⟩, T.mono (le_seen a) hl.2, T.mono (le_seen a) hl'.2⟩)
  exact ⟨m, fun b l h ↦ hm l.2 b ⟨l.1, h⟩⟩

/-! ### What comes after the stage

Over the iteration up to c we consider the conditions for the stages beyond c, together with the
elements of T. Nothing is said about the Cohen places beyond c, and so the stages are compared at
the trivial Cohen condition, and hence at all Cohen conditions. The elements of T are compared
uniformly, too. All of this is directed closed for families of size c, since every stage beyond c is
a larger cardinal.
-/

variable (w) in
/-- What comes after c, as a name over the iteration up to c: the conditions at the stages beyond c
and the elements of T, both of them compared at all conditions with the same part up to c. -/
def rest : PosetName (N.iteration.On P w.upTo) (N.iteration.Values w.beyond × X) :=
  (N.iteration.tail w.beyond w.isClosed_upTo).prodName
    (uniformAlong T (UniformIteration.part w.isClosed_upTo (subset_univ _)).take)

variable (w) in
/-- This name is forced to be directed closed for families of size at most c. -/
theorem rest_directedClosed (few : #P < N.a) (closed : T.IsDirectedClosed N.ξ) :
    w.rest.IsDirectedClosed (Order.succ #(Iio w.c)) := by
  have lt {d} (h : N.IsStage d) (hd : .stage d h ∈ w.beyond) : w.c < d := by
    refine not_le.mp fun l ↦ hd.2 (.inl ?_)
    rcases l.eq_or_lt with rfl | l
    · exact .inl rfl
    exact .inr l
  refine PosetName.IsDirectedClosed.both (tail_directedClosed _ (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_)
    ((uniformAlong_directedClosed _ closed).mono
      (N.high.isSuccLimit.succ_lt (mk_predecessors_lt _ w.c)).le)
  · cases x with
    | cohen i => exact (hx.2 (.inr ⟨i, rfl⟩)).elim
    | stage d h =>
      exact insert_subset (lt h hx) fun y (hy : y.ordinal < w.c) ↦ lt_trans hy (lt h hx)
  · cases x with
    | cohen i => exact (hx.2 (.inr ⟨i, rfl⟩)).elim
    | stage d h =>
      exact (stage_directedClosed few h).mono (Order.succ_le_of_lt (h.card_lt (lt h hx)))
  intro I small s ok sub
  refine N.isSupport_iUnion small ok fun e _ _ j x hx l ↦ ?_
  cases x with
  | cohen i => exact ((sub j hx).2 (.inr ⟨i, rfl⟩)).elim
  | stage d h => exact (Order.succ_le_of_lt (h.card_lt (lt h (sub j hx)))).trans (le_of_lt l)

end Point

/-! ### Conditions which fit

The embedding is represented as follows. A condition r of P ∗ L ∗ T is regarded as the value at z of
an element of j(P ∗ L ∗ T). When does it lie below the image of k, where k is a condition of P ∗ L ∗
T, and below an element y of the tail at z? It has to lie below the image of some extension of k
which is seen at z, in its part up to the stage c; and beyond c it has to lie below y. In this case
we say that r fits k and y. The Cohen part of r will be considered separately.

The heart of the matter is `Fits.determined`. It says that everything which is said by r is said by
a condition which is seen at z, an element of the tail, and the Cohen part of r.
-/

namespace Point
variable {T : PosetName (N.iteration.On P univ) X} {w : Point T} {l : w.part.TwoStep} {m : X}
    {k k' r r' : T.TwoStep} {y y' : N.iteration.Values w.beyond × X}

variable (w) in
/-- The comparison of the conditions at the stages beyond c, where the Cohen part is taken into
account. -/
abbrev late : PosetName (N.iteration.On P (w.upTo ∪ N.cohenSet)) (N.iteration.Values w.beyond) :=
  N.iteration.tail w.beyond w.isClosed_union

/-- What is forced in `rest` at the part of b up to c is forced by b. -/
theorem rest_le {b : N.iteration.On P univ} (h : w.rest.le (b.restrict w.upTo) y y') :
    w.late.le (b.restrict _) y.1 y'.1 ∧ T.le b y.2 y'.2 :=
  ⟨tail_restrict_mono w.isClosed_upTo w.isClosed_union subset_union_left disjoint_sdiff_left h.1,
    h.2 b le_rfl⟩

/-- Say that a condition r of the iteration with T fits k and y at the point w if and only if its
part up to c lies below the image of a condition which is seen at w and extends k, and if r forces
that its other parts extend y. -/
def Fits (w : Point T) (k : T.TwoStep) (y : N.iteration.Values w.beyond × X) (r : T.TwoStep) :
    Prop :=
  (∃ l, w.seen l ≤ k ∧ r.1.restrict w.upTo ≤ w.image l) ∧
    w.late.le (r.1.restrict _) (r.1.restrict w.beyond).2 y.1 ∧ T.le r.1 r.2 y.2

/-- If r fits k and y, then so does every extension of r. -/
theorem Fits.lower (h : Fits w k y r) (l : r' ≤ r) : Fits w k y r' := by
  obtain ⟨⟨l₀, a, b⟩, c, d⟩ := h
  refine ⟨⟨l₀, a, (restrict_mono w.isClosed_upTo l.1).trans b⟩, PosetName.trans _ ?_
    (PosetName.mono _ (restrict_mono w.isClosed_union l.1) c), T.trans l.2 (T.mono l.1 d)⟩
  exact (tail_le_restrict w.isClosed_union).mpr ((le_iff_restrict w.isClosed_union).mp l.1).2

/-- If r fits k' and y', if k' extends k, and if the image of every condition which is seen at w and
extends k' forces that y' extends y, then r fits k and y. -/
theorem Fits.mono (h : Fits w k' y' r) (l : k' ≤ k)
    (g : ∀ l, w.seen l ≤ k' → w.rest.le (w.image l) y' y) : Fits w k y r := by
  obtain ⟨⟨l₀, a, b⟩, c, d⟩ := h
  have e := rest_le (PosetName.mono _ b (g l₀ a))
  exact ⟨⟨l₀, a.trans l, b⟩, PosetName.trans _ c e.1, T.trans d e.2⟩

/-- If r fits k and some y, where the element of T in y lies below the master condition m, then r
extends k. -/
theorem Fits.old (hm : ∀ b l, b.restrict w.upTo ≤ w.image l → T.le b m l.2.val)
    (hy : w.rest.ForcedByAll y (N.iteration.nil _, m)) (h : Fits w k y r) : r ≤ k := by
  obtain ⟨⟨l, a, b⟩, -, d⟩ := h
  have e := le_seen b
  exact ⟨e.trans a.1, T.trans d (T.trans (rest_le (hy _)).2 (T.trans (hm _ _ b) (T.mono e a.2)))⟩

/-- Suppose that k is seen at the point. Then for every y and every extension v of the Cohen part of
k there is some r which fits k and y and has the Cohen part v. -/
theorem exists_fits (few : #P < N.a) (l : w.part.TwoStep) (y : N.iteration.Values w.beyond × X)
    {v} (h : v ≤ cohenPart few (w.seen l).1) :
    ∃ r, Fits w (w.seen l) y r ∧ cohenPart few r.1 = v := by
  -- We take the image of k up to c, and y beyond c. Then we extend the Cohen part.
  let b := (w.image l).join y.1
  have hl : (w.image l).restrict (N.before w.c) = l.1 :=
    congrArg (fun e ↦ e.1) (w.step.apply_symm_apply (l.1, w.code l.2))
  have hb : b.restrict N.cohenSet = (w.seen l).1.restrict N.cohenSet := by
    refine On.ext (congrArg (fun p ↦ p.1) hl) fun x hx ↦ ?_
    rw [restrict_at _ hx, restrict_at _ hx]
    refine Eq.trans ?_ (restrict_at l.1 (mem_univ x)).symm
    by_cases h : x ∈ N.before w.c
    · exact (join_in (mem_insert_of_mem _ h)).trans
        ((restrict_at _ h).symm.trans (congrArg (fun p ↦ p.2 x) hl))
    refine (join_out ?_).trans ((y.1.out fun k ↦ k.2 (.inr hx)).trans (l.1.2.out h).symm)
    rintro (rfl | k)
    · exact nomatch hx.choose_spec
    exact h k
  obtain ⟨q, hq, e, same⟩ := exists_cohenPart_eq few b (h.trans ((cohenPart_le_iff few).mpr hb.ge))
  refine ⟨(q, y.2), ⟨⟨l, le_rfl, (restrict_mono w.isClosed_upTo hq).trans_eq restrict_join⟩, ?_,
    T.refl _ _⟩, e⟩
  have : (q.restrict w.beyond).2 = y.1 := Subtype.ext (funext fun x ↦ by
    by_cases hx : x ∈ w.beyond
    · exact (restrict_at q hx).trans ((same x fun h ↦ hx.2 (.inr h)).trans
        (join_out fun h ↦ hx.2 (.inl h)))
    exact ((q.restrict _).2.out hx).trans (y.1.out hx).symm)
  exact this ▸ PosetName.refl _ _ _

/-- Suppose that r fits k and y. Then there are an extension of k which is seen at the point, and
some y' below y, such that everything which fits these two and extends the Cohen part of r is an
extension of r. -/
theorem Fits.determined (few : #P < N.a) (closed : T.IsDirectedClosed N.ξ) (h : Fits w k y r) :
    ∃ l, w.seen l ≤ k ∧ r.1 ≤ (w.seen l).1 ∧ ∃ y', w.rest.ForcedByAll y' y ∧
      ∀ r', Fits w (w.seen l) y' r' → cohenPart few r'.1 ≤ cohenPart few r.1 → r' ≤ r := by
  obtain ⟨⟨l₀, a, b⟩, c, d⟩ := h
  obtain ⟨l, hl, e, e'⟩ := exists_image b
  -- We correct the comparisons with y, so that they are true at all conditions.
  obtain ⟨g, g₁, g₂⟩ := tail_canCorrectNames w.isClosed_union (fun x _ ↦
    (iterand_directedClosed few x).refines N.reg.aleph0_le) _ _ _ c
  obtain ⟨x, x₁, x₂⟩ := closed.refines N.high.aleph0_lt.le _ _ _ d
  refine ⟨l, (seen_le_iff.mpr hl).trans a, le_seen e, (g, x), fun s ↦
    ⟨(tail_restrict_iff w.isClosed_upTo w.isClosed_union subset_union_left disjoint_sdiff_left).mp
      (g₂ _), fun p _ ↦ x₂ p⟩, ?_⟩
  rintro r' ⟨⟨l', a', b'⟩, c', d'⟩ v
  have low : r'.1.restrict (w.upTo ∪ N.cohenSet) ≤ r.1.restrict (w.upTo ∪ N.cohenSet) := by
    have h₁ := (b'.trans (image_le_iff.mpr (seen_le_iff.mp a'))).trans e'
    have h₂ := (cohenPart_le_iff few).mp v
    rw [restrict_le_restrict w.isClosed_upTo] at h₁
    rw [restrict_le_restrict isClosed_cohenSet] at h₂
    exact (restrict_le_restrict w.isClosed_union).mpr ⟨h₁.1, fun x hx ↦ hx.elim (h₁.2 x) (h₂.2 x)⟩
  have h : r'.1 ≤ r.1 := (le_iff_restrict w.isClosed_union).mpr ⟨low,
    (tail_le_restrict w.isClosed_union).mp (PosetName.trans _ c' (PosetName.mono _ low g₁))⟩
  exact ⟨h, T.trans d' (T.mono h x₁)⟩

end Point

/-! ### The tail

Now let a point w(z) and a master condition m(z) be given for every z.
-/

section
variable {Z : Type u} {U : Measure N.ξ Z} {T : PosetName (N.iteration.On P univ) X}
    (w : Z → Point T) (m : Z → X)

/-- The elements of the tail at z: what comes after the stage of w(z), where the element of T is
forced to extend the master condition m(z). -/
abbrev TailAt (z : Z) := {y : N.iteration.Values (w z).beyond × X //
  (w z).rest.ForcedByAll y (N.iteration.nil _, m z)}

/-- The tail. A condition k forces at z that x extends y if this is forced by the images of all
extensions of k which are seen at z. -/
def tailData (few : #P < N.a) (stages : IsNormalFineFor U fun z ↦ Iio (w z).c)
    (known : IsNormalFineFor U fun z ↦ (w z).known) :
    UltraproductData U T.TwoStep (TailAt w m) where
  seen z := range (w z).seen
  sort := (((conditions_normal few stages).congr (.of_forall fun z ↦ Set.ext fun p ↦
    mem_trivialOutside.symm)).prod known).congr (.of_forall fun z ↦ Set.ext fun k ↦
      ⟨fun ⟨⟨d, h⟩, hx⟩ ↦ ⟨(d, ⟨k.2, hx⟩), Prod.ext h rfl⟩, by
        rintro ⟨l, rfl⟩; exact ⟨⟨l.1, rfl⟩, l.2.property⟩⟩)
  le z k x y := ∀ l, (w z).seen l ≤ k → (w z).rest.le ((w z).image l) x.val y.val
  refl _ _ _ _ _ := PosetName.refl _ _ _
  trans h g l hl := PosetName.trans _ (h l hl) (g l hl)
  mono h := .of_forall fun _ _ _ g l hl ↦ g l (hl.trans h)
  dense {z k x y} _ h l hl := PosetName.dense _ fun s hs ↦ by
    obtain ⟨l₁, h₁, a, b⟩ := Point.exists_image hs
    obtain ⟨_, h₂, ⟨l₂, rfl⟩, g⟩ := h _ ((Point.seen_le_iff.mpr h₁).trans hl) ⟨l₁, rfl⟩
    exact ⟨_, (Point.image_le_iff.mpr (Point.seen_le_iff.mp h₂)).trans b, g l₂ le_rfl⟩

variable {w m}

/-- The tail is forced to be <ξ-directed closed. -/
theorem tailData_directedClosed (few : #P < N.a) (closed : T.IsDirectedClosed N.ξ)
    (stages : IsNormalFineFor U fun z ↦ Iio (w z).c)
    (known : IsNormalFineFor U fun z ↦ (w z).known) :
    (tailData w m few stages known).ultraproduct.IsDirectedClosed N.ξ := by
  have inf := N.high.aleph0_lt.le
  have _ (z) : Nonempty (TailAt w m z) := ⟨⟨_, fun _ ↦ PosetName.refl _ _ _⟩⟩
  refine (tailData w m few stages known).ultraproduct_directedClosed inf le_rfl fun e he ↦ ?_
  -- For almost every z there are at least e+1 ordinals below the stage of z.
  obtain ⟨x, hx⟩ := exists_le_card_Iio (add_lt_of_lt inf he (one_lt_aleph0.trans_le inf))
  refine (stages.fine x).mono fun z hz I small f A keep act ↦ ?_
  have size : #(Option I) < Order.succ #(Iio (w z).c) := by
    rw [mk_option]
    exact Order.lt_succ_iff.mpr ((add_le_add_left (Order.lt_succ_iff.mp small) 1).trans
      (hx.trans (mk_le_mk_of_subset (Iio_subset_Iio (le_of_lt hz)))))
  obtain ⟨y, hy, h⟩ := ((w z).rest_directedClosed few closed).below size
    (f := fun i ↦ (f i).val) (A := fun i s ↦ ∃ l, A i ((w z).seen l) ∧ s ≤ (w z).image l)
    (fun i _ _ l ⟨k, a, h⟩ ↦ ⟨k, a, l.trans h⟩) (by
      rintro s i j ⟨l, a, h⟩ ⟨l', a', h'⟩
      obtain ⟨l₀, h₀, b, c⟩ := Point.exists_image h
      have h₀' := Point.image_le_iff.mp (c.trans h')
      obtain ⟨_, h₁, ⟨l₁, rfl⟩, k, hk, u, v⟩ := act _ ⟨l₀, rfl⟩ i j
        (keep i (Point.seen_le_iff.mpr h₀) a) (keep j (Point.seen_le_iff.mpr h₀') a')
      exact ⟨_, (Point.image_le_iff.mpr (Point.seen_le_iff.mp h₁)).trans c, k,
        ⟨l₁, hk, le_rfl⟩, u l₁ le_rfl, v l₁ le_rfl⟩) fun i s _ ↦ (f i).property s
  exact ⟨⟨y, hy⟩, fun i k _ a l hl ↦ h i _ ⟨l, keep i hl a, le_rfl⟩⟩

/-! ### The embedding lifts

We force over P ∗ L ∗ T with the tail and with new Cohen conditions. A condition r of P ∗ L ∗ T lies
below the image of a condition (k,(p,q)) of this partial ordering, at z, if r fits k and p(z), and
if the Cohen part of r has the values which are required by q. The main point is genericity: if g(z)
lies below the image of (k,(p,q)) for almost every z, then this condition has an extension whose
image lies below g. We apply `Fits.determined` at every z. By normality we get the same extension k₁
of k for almost every z, and the new elements of the tail form a function on Z. For the Cohen parts
we use the genericity of the lifting for Cohen forcing, from MitchellForcing/CohenForcing.
-/

variable (few : #P < N.a) (closed : T.IsDirectedClosed N.ξ)
    (stages : IsNormalFineFor U fun z ↦ Iio (w z).c)
    (known : IsNormalFineFor U fun z ↦ (w z).known)

/-- The embedding lifts to the extension by the iteration and T. The lifting exists after forcing
with the tail and with new Cohen conditions. -/
def lifting (hm : ∀ z b l, b.restrict (w z).upTo ≤ (w z).image l → T.le b (m z) l.2.val) :
    EmbeddingLifts U ((tailData w m few stages known).ultraproduct.prodName (cohenPoset N.b
      (T.fst.comp root) (NewCohenConditions.NewCoordinate U (Idx N.ξ)))).fst where
  mark f z r := (w z).Fits f.1 (f.2.1 z).val r ∧
    NewCohenConditions.Answers f.2.2 z (cohenPart few r.1)
  old {f z r} h := h.1.old (hm z) (f.2.1 z).property
  lower l h := ⟨h.1.lower l, h.2.down ((cohenPart_le_iff few).mpr
    (restrict_mono isClosed_cohenSet l.1))⟩
  possible f := by
    filter_upwards [(tailData w m few stages known).sort.fine f.1,
      NewCohenConditions.exists_answers N.reg.aleph0_le N.b_lt (cohenPart few f.1.1) f.2.2] with
      z ⟨l, hl⟩ ⟨v, hv, a⟩
    obtain ⟨r, h, e⟩ := Point.exists_fits few l (f.2.1 z).val (hl ▸ hv)
    exact ⟨r, hl ▸ h, e ▸ a⟩
  mono {f f'} l := by
    filter_upwards [l.2.1] with z a r h
    refine ⟨h.1.mono l.1 a, h.2.of_forced fun g n e ↦ ?_⟩
    obtain ⟨n', e', b⟩ := l.2.2 g n e
    exact ⟨n', e', (bitPoset P).mono (h.1.old (hm z) (f'.2.1 z).property).1.1 b⟩
  split f g hg := by
    -- We apply `Fits.determined` to the value of g at z.
    have each (z) : ∃ (k₀ : T.TwoStep) (y : TailAt w m z),
        (w z).rest.ForcedByAll y.val (f.2.1 z).val ∧ ((w z).Fits f.1 (f.2.1 z).val (g z) →
          k₀ ∈ range (w z).seen ∧ k₀ ≤ f.1 ∧ (g z).1 ≤ k₀.1 ∧ ∀ r, (w z).Fits k₀ y.val r →
            cohenPart few r.1 ≤ cohenPart few (g z).1 → r ≤ g z) := by
      by_cases h : (w z).Fits f.1 (f.2.1 z).val (g z)
      · obtain ⟨l, a, b, y, hy, u⟩ := h.determined few closed
        exact ⟨_, ⟨y, fun s ↦ PosetName.trans _ (hy s) ((f.2.1 z).property s)⟩, hy, fun _ ↦
          ⟨⟨l, rfl⟩, a, b, u⟩⟩
      exact ⟨f.1, f.2.1 z, fun _ ↦ PosetName.refl _ _ _, fun k ↦ (h k).elim⟩
    choose k₀ y hy hk using each
    -- By normality we get the same extension k₁ of the first coordinate for almost every z.
    obtain ⟨k₁, n⟩ := (tailData w m few stages known).sort.press (fun k₁ z ↦ k₁ ≤ f.1 ∧
      ((g z).1 ≤ k₁.1 ∧ NewCohenConditions.Answers f.2.2 z (cohenPart few (g z).1)) ∧
        ∀ r, (w z).Fits k₁ (y z).val r → cohenPart few r.1 ≤ cohenPart few (g z).1 → r ≤ g z)
      (hg.mono fun z h ↦ have ⟨a, b, c, d⟩ := hk z h.1; ⟨k₀ z, a, b, ⟨c, h.2⟩, d⟩)
    have mono {p q : N.iteration.On P univ} (l : p ≤ q) : cohenPart few p ≤ cohenPart few q :=
      (cohenPart_le_iff few).mpr (restrict_mono isClosed_cohenSet l)
    -- Then we extend its Cohen part and the new Cohen condition, such that the image lies below the
    -- Cohen part of g.
    obtain ⟨v, hv, q, hq, e⟩ := NewCohenConditions.exists_pair_below (bitPoset_isSymmetric.pull _)
      (few.trans N.below) (letters N.high.isStrongLimit (few.trans N.below)) N.reg.aleph0_le N.b_lt
      (cohenPart few k₁.1) f.2.2 (fun z ↦ cohenPart few (g z).1)
      (n.mono fun z h ↦ ⟨mono h.2.1.1, h.2.1.2⟩)
    obtain ⟨p, hp, rfl, _⟩ := exists_cohenPart_eq few k₁.1 hv
    have l₂ : (show T.TwoStep from (p, k₁.2)) ≤ k₁ := ⟨hp, T.refl _ _⟩
    refine ⟨((p, k₁.2), (y, q)), ⟨l₂.trans n.exists.choose_spec.1, .of_forall fun z l _ ↦ hy z _,
      PosetName.supportProd_ext hq _⟩, ?_⟩
    filter_upwards [n, e] with z a b r h
    exact a.2.2 r (h.1.mono l₂ fun _ _ ↦ PosetName.refl _ _ _)
      (b _ (mono (h.1.old (hm z) (y z).property).1) h.2)

end

variable (N) in
/-- Let the function f of the preparation anticipate all sets of size less than χ, where χ is a
strong limit cardinal. Let T be a name over P with the preparation for a partial ordering with fewer
than χ elements, which is forced to be <ξ-directed closed, and let E be a set with fewer than χ
elements. Then there is a measure for ξ which anticipates E, and the embedding which is given by
this measure lifts to the extension by P, the preparation and T. The lifting exists in the extension
by a tail L, which is forced to be <ξ-directed closed and not empty, and by new Cohen subsets of b.
-/
theorem exists_lifting (few : #P < N.a) {χ : Cardinal.{u}} (lim : χ.IsStrongLimit)
    (super : N.f.AnticipatesBelow χ) {E : Type u}
    (T : PosetName (N.name P).TwoStep X) (closed : T.IsDirectedClosed N.ξ) (sX : #X < χ)
    (sE : #E < χ) :
    ∃ (Z : Type u) (U : Measure N.ξ Z) (pt : Z → Idx N.ξ) (tr : Z → Set E),
      Anticipates U N.f E pt tr ∧ ∃ (J Lab : Type u) (L : PosetName T.TwoStep Lab),
        Nonempty Lab ∧ L.IsDirectedClosed N.ξ ∧ Nonempty (EmbeddingLifts U
          (L.prodName (cohenPoset N.b (T.fst.comp (N.name P).fst) J)).fst) := by
  -- We read T as a name over the conditions of the iteration.
  let i : N.iteration.On P univ ≃o (N.name P).TwoStep := nameIso
  let T' := T.pull (projectionOfIso i)
  have closed' : T'.IsDirectedClosed N.ξ := closed.initial (.ofIso i.symm)
  let j : T.TwoStep ≃o T'.TwoStep := {
    toEquiv := Equiv.refl _
    map_rel_iff' := and_congr_left' i.le_iff_le.symm }
  obtain ⟨Z, U, pt, tr, h, w, stages, known⟩ := exists_points few lim super closed' sX sE
  choose m hm using fun z ↦ (w z).exists_master closed'
  let D := tailData w m few stages known
  exact ⟨Z, U, pt, tr, h, _, _, D.ultraproduct.pull (projectionOfIso j),
    ⟨fun z ↦ ⟨(N.iteration.nil _, m z), fun _ ↦ PosetName.refl _ _ _⟩⟩,
    (tailData_directedClosed few closed' stages known).initial (.ofIso j.symm),
    ⟨(lifting few closed' stages known hm).congr (σ := PosetName.fst _)
      { toEquiv := Equiv.refl _, map_rel_iff' := and_congr_left' j.le_iff_le } j.symm
      fun _ ↦ rfl⟩⟩

end TreeProperty.PartialMemory.Preparation
