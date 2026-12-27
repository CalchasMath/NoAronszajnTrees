module

public import Mathlib.Data.Set.Piecewise
public import NoAronszajn.Forcing.FullSupportIterations

/-!
# Rearranging the steps of an iteration

The forcing at one index is an iteration with full support which has several kinds of steps. In the
proofs we have to look at it from many sides. If an embedding with critical point ξ is to be lifted,
then we want to see first a small partial ordering, then the preparation of ξ, then a closed partial
ordering, and finally what stands beside all this. For the chain condition at ξ we want to separate
the steps before ξ from the later ones. And when the global iteration is defined, then the whole
forcing is one single name. Each of these rearrangements is a matter of routine, but there are many
of them, and none can be written down in one line. In this chapter we develop a calculus which does
the work once and for all.

**The idea.** Let an iteration with full support be given. It begins with a partial ordering W, and
it has a set X of steps. A condition consists of an element w of W and of a function q which assigns
to every step k a condition q(k). Now let D be a set of steps. We say that a partial ordering C
*describes* the steps in D if every condition (w,q) gives us a condition of C, where three things
are true: the condition of C depends only on w and on the values of q in D; two of these conditions
are compared in C in the same way as they are compared at the steps in D; and every condition of C
arises in this way. In the same sense a C-name for a partial ordering can describe a set G of
*further* steps.

The advantage is that descriptions can be put together. The partial ordering W describes the empty
set of steps. If C describes the steps in D, and if the C-name Ṙ describes the steps in G, then C ∗
Ṙ describes the steps in D ∪ G. If two C-names describe the steps in G and in G', then their product
describes the steps in G ∪ G'. A single step k is described by the name which belongs to it,
provided that everything which k sees can be read off from the conditions of C. So in order to write
the iteration in the form (P ∗ L) ∗ (Ṙ × Ṡ) we only have to say which steps belong to L, to Ṙ and to
Ṡ.

What do we gain if C describes the steps in D? The iteration projects to C, and C is even an initial
part of the iteration if every step has a largest condition. If names for conditions can be
corrected at the steps outside D, then the iteration is covered by the product of C with the term
forcings for these steps; this is the form in which Easton's argument separates closed partial
orderings from those with a chain condition. If C describes all steps, then C and the iteration are
the same as forcings, and they have the same completions.

Finally, let G be a set of steps which do not see anything outside D ∪ G. Then these steps form an
iteration with full support over C. So a closed part of the iteration can be cut out and treated on
its own.

The last two sections are about uniform comparison and about iterations with one more step at the
end.

## Main definitions

* `FullSupportIteration.Description`: a partial ordering C describes the steps in D.
* `FullSupportIteration.Description.Further`: a C-name describes further steps.
* `FullSupportIteration.Description.twoStep`, `FullSupportIteration.Description.Further.single`,
  `FullSupportIteration.Description.Further.prod`, `FullSupportIteration.Description.Further.all`:
  how descriptions are put together.
* `FullSupportIteration.Description.over`: a set of further steps as an iteration over C.
* `FullSupportIteration.snoc`: an iteration with one more step at the end.

## Main results

* `FullSupportIteration.Description.restrict`, `FullSupportIteration.Description.initialPart`: the
  iteration projects to C, and C is an initial part of it.
* `FullSupportIteration.Description.cover`: the iteration is covered by C and the term forcings of
  the other steps.
* `FullSupportIteration.Description.completion`: if C describes all steps, then a completion of C is
  also a completion of the iteration.
* `FullSupportIteration.Description.uniform`: a description of steps at which uniform comparison
  makes no difference.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty

namespace FullSupportIteration
open Iterations Posets
variable {W X : Type u} [Preorder W] [LinearOrder X] {V : X → Type u}
    {T : FullSupportIteration W X V} {D D' G G' : Set X}

/-! ### Descriptions

First we define what it means that a partial ordering, or a name over it, describes a set of steps.
Then we show how to obtain such descriptions. We begin with W, which describes the empty set, and we
add steps by means of names. All proofs are short: they only collect the values at the steps in one
set and at the steps in another one.
-/

variable (T D) in
/-- The partial ordering C *describes* the steps in D if every condition of the iteration gives a
condition of C, which depends only on its values at the steps in D; if two conditions are compared
in C in the same way as at the steps in D; and if every condition of C is obtained in this way. -/
structure Description (C : Type u) [Preorder C] where
  of : W → (∀ k, V k) → C
  loc : ∀ {w q q'}, (∀ k ∈ D, q k = q' k) → of w q = of w q'
  le_iff : ∀ {w w' q q'}, of w q ≤ of w' q' ↔
    w ≤ w' ∧ ∀ k ∈ D, (T.R k).le (T.see k w q) (q k) (q' k)
  onto : ∀ c, ∃ w q, of w q = c

namespace Description
variable {C C' Y Y' : Type u} [Preorder C] [Preorder C'] (d : T.Description D C)

/-- Let C describe the steps in D. A C-name R for a partial ordering *describes* the steps in G if
every condition of the iteration gives a condition of R, which depends only on its values at the
steps in G; if two such conditions are compared by R in the same way as at the steps in G; and if
every condition of R is obtained in this way. -/
structure Further (G : Set X) (R : PosetName C Y) where
  of : (∀ k, V k) → Y
  loc : ∀ {q q'}, (∀ k ∈ G, q k = q' k) → of q = of q'
  le_iff : ∀ {w q q'}, R.le (d.of w q) (of q) (of q') ↔
    ∀ k ∈ G, (T.R k).le (T.see k w q) (q k) (q' k)
  onto : Function.Surjective of

variable (T) in
/-- W describes the empty set of steps. (The function x is only needed to have a condition at all.)
-/
def start (x : ∀ k, V k) : T.Description ∅ W where
  of w _ := w
  loc _ := rfl
  le_iff := (and_iff_left fun _ h ↦ h.elim).symm
  onto w := ⟨w, x, rfl⟩

/-- We may write the set of steps in another way. -/
def congr (h : ∀ k, k ∈ D' ↔ k ∈ D) : T.Description D' C where
  of := d.of
  loc e := d.loc fun k hk ↦ e k ((h k).mpr hk)
  le_iff := d.le_iff.trans (and_congr_right' (forall_congr' fun k ↦ imp_congr_left (h k).symm))
  onto := d.onto

/-- If all conditions of the other steps are equivalent, then C describes all steps. -/
def grow (h : ∀ k ∉ D, ∀ e x y, (T.R k).le e x y) : T.Description univ C where
  of := d.of
  loc e := d.loc fun k _ ↦ e k trivial
  le_iff := d.le_iff.trans (and_congr_right' ⟨fun a k _ ↦ (em (k ∈ D)).elim (a k) (h k · _ _ _),
    fun a k _ ↦ a k trivial⟩)
  onto := d.onto

/-- Partial orderings which are isomorphic to C describe the same steps. -/
def map (e : C ≃o C') : T.Description D C' where
  of w q := e (d.of w q)
  loc h := congrArg e (d.loc h)
  le_iff := e.le_iff_le.trans d.le_iff
  onto c := by
    obtain ⟨w, q, h⟩ := d.onto (e.symm c)
    exact ⟨w, q, (e.eq_symm_apply).mp h⟩

variable {d} {R : PosetName C Y} {R' : PosetName C Y'}

/-- If C describes the steps in D, and if the C-name R describes the steps in G, then the two-step
iteration C ∗ R describes the steps in D and G. -/
def twoStep (h : d.Further G R) (dis : ∀ k ∈ G, k ∉ D) : T.Description (D ∪ G) R.TwoStep where
  of w q := (d.of w q, h.of q)
  loc e := Prod.ext (d.loc fun k hk ↦ e k (.inl hk)) (h.loc fun k hk ↦ e k (.inr hk))
  le_iff := (and_congr d.le_iff h.le_iff).trans (and_assoc.trans
    (and_congr_right' forall_mem_union.symm))
  onto := by
    rintro ⟨c, y⟩
    obtain ⟨w, q, rfl⟩ := d.onto c
    obtain ⟨q', rfl⟩ := h.onto y
    exact ⟨w, D.piecewise q q', Prod.ext (d.loc fun _ ↦ D.piecewise_eq_of_mem q q')
      (h.loc fun k hk ↦ D.piecewise_eq_of_notMem q q' (dis k hk))⟩

namespace Further

/-- A single step k is described by a name R whose conditions are given by those of the step. -/
def single (x : ∀ k, V k) (k : X) {f : V k → Y} (on : Function.Surjective f)
    (h : ∀ w q y y', R.le (d.of w q) (f y) (f y') ↔ (T.R k).le (T.see k w q) y y') :
    d.Further {k} R where
  of q := f (q k)
  loc e := congrArg f (e k rfl)
  le_iff := (h _ _ _ _).trans ⟨fun l _ e ↦ by subst e; exact l, fun l ↦ l k rfl⟩
  onto y := by
    obtain ⟨y, rfl⟩ := on y
    exact ⟨Function.update x k y, congrArg f (Function.update_self _ _ _)⟩

/-- The partial ordering with one element describes the empty set of steps. -/
def none (x : ∀ k, V k) : d.Further ∅ (PosetName.ofGround C PUnit.{u+1}) where
  of _ := ⟨⟩
  loc _ := rfl
  le_iff := ⟨fun _ _ h ↦ h.elim, fun _ ↦ le_rfl⟩
  onto _ := ⟨x, rfl⟩

/-- Two names over C which describe the steps in G and in G' may stand beside each other. -/
def prod (h : d.Further G R) (h' : d.Further G' R') (dis : ∀ k ∈ G', k ∉ G) :
    d.Further (G ∪ G') (R.prodName R') where
  of q := (h.of q, h'.of q)
  loc e := Prod.ext (h.loc fun k hk ↦ e k (.inl hk)) (h'.loc fun k hk ↦ e k (.inr hk))
  le_iff := (and_congr h.le_iff h'.le_iff).trans forall_mem_union.symm
  onto := by
    rintro ⟨y, y'⟩
    obtain ⟨q, rfl⟩ := h.onto y
    obtain ⟨q', rfl⟩ := h'.onto y'
    exact ⟨G.piecewise q q', Prod.ext (h.loc fun _ ↦ G.piecewise_eq_of_mem q q')
      (h'.loc fun k hk ↦ G.piecewise_eq_of_notMem q q' (dis k hk))⟩

/-- The same for a family of names. -/
def all {J : Type u} {G : J → Set X} {Y : J → Type u} {R : ∀ j, PosetName C (Y j)}
    (x : ∀ k, V k) (h : ∀ j, d.Further (G j) (R j)) (dis : ∀ {i j k}, k ∈ G i → k ∈ G j → i = j) :
    d.Further {k | ∃ j, k ∈ G j} (PosetName.all R) where
  of q j := (h j).of q
  loc e := funext fun j ↦ (h j).loc fun k hk ↦ e k ⟨j, hk⟩
  le_iff := (forall_congr' fun j ↦ (h j).le_iff).trans
    ⟨fun a k ⟨j, hk⟩ ↦ a j k hk, fun a j k hk ↦ a k ⟨j, hk⟩⟩
  onto y := by
    choose q hq using fun j ↦ (h j).onto (y j)
    refine ⟨fun k ↦ if e : ∃ j, k ∈ G j then q e.choose k else x k, funext fun j ↦ ?_⟩
    refine ((h j).loc fun k hk ↦ ?_).trans (hq j)
    have e : ∃ j, k ∈ G j := ⟨j, hk⟩
    rw [dite_eq_left e, dis e.choose_spec hk]

/-- A description over C can be read over a partial ordering which describes more steps. -/
def pull (h : d.Further G R) {d' : T.Description D' C'} (π : Projection C' C)
    (fac : ∀ w q, π (d'.of w q) = d.of w q) : d'.Further G (R.pull π) where
  of := h.of
  loc := h.loc
  le_iff := (R.le_congr (fac _ _)).trans h.le_iff
  onto := h.onto

/-- The conditions of R may be given other names by a bijection e. -/
def recode (h : d.Further G R) (e : Y' ≃ Y) (same : ∀ c x y, R'.le c x y ↔ R.le c (e x) (e y)) :
    d.Further G R' where
  of q := e.symm (h.of q)
  loc a := congrArg e.symm (h.loc a)
  le_iff := (same _ _ _).trans (by simpa using h.le_iff)
  onto y := (h.onto (e y)).imp fun _ k ↦ (congrArg e.symm k).trans (e.symm_apply_apply y)

/-- We may write the set of steps in another way. -/
def congr (h : d.Further G R) (e : ∀ k, k ∈ G' ↔ k ∈ G) : d.Further G' R where
  of := h.of
  loc a := h.loc fun k hk ↦ a k ((e k).mpr hk)
  le_iff := h.le_iff.trans (forall_congr' fun k ↦ imp_congr_left (e k).symm)
  onto := h.onto

end Further

/-! ### What we gain from a description

Let C describe the steps in D. Every condition c of C comes from a condition of the iteration. We
may keep its values at the steps in D and choose the other values as we like. This gives us a
projection from the iteration to C, and it shows that C is an initial part of the iteration if we
choose the largest conditions. If we choose the other values as elements of the term forcings, then
we see that the iteration is covered by a product.
-/

variable (d)

/-- The condition of W which belongs to a condition of C. -/
def base (c : C) : W := (d.onto c).choose

/-- The values which belong to the condition c of C at the steps in D, and values given by x at the
other steps. -/
def extend (c : C) (x : ∀ k, V k) : ∀ k, V k := D.piecewise (d.onto c).choose_spec.choose x

/-- This condition of the iteration gives us c again. -/
theorem of_extend (c : C) (x : ∀ k, V k) : d.of (d.base c) (d.extend c x) = c :=
  (d.loc fun _ ↦ D.piecewise_eq_of_mem _ x).trans (d.onto c).choose_spec.choose_spec

/-- At the steps outside D the values are those of x. -/
theorem extend_out {c : C} {x : ∀ k, V k} {k : X} (h : k ∉ D) : d.extend c x k = x k :=
  D.piecewise_eq_of_notMem _ x h

/-- One condition extends another one if this is true of the conditions of C which belong to them,
and at all steps outside D. -/
theorem le_of {w w' : W} {q q' : ∀ k, V k} (h : d.of w q ≤ d.of w' q')
    (k : ∀ k ∉ D, (T.R k).le (T.see k w q) (q k) (q' k)) :
    (show T.toName.TwoStep from (w, q)) ≤ (w', q') :=
  have l := d.le_iff.mp h
  ⟨l.1, fun i ↦ (em (i ∈ D)).elim (l.2 i) (k i)⟩

/-- The iteration projects to C. -/
def restrict : Projection T.toName.TwoStep C where
  toFun z := d.of z.1 z.2
  mono _ _ l := d.le_iff.mpr ⟨l.1, fun k _ ↦ l.2 k⟩
  lift z c l := ⟨(d.base c, d.extend c z.2), d.le_of ((d.of_extend _ _).trans_le l)
    fun _ hk ↦ (T.R _).le_of_eq (d.extend_out hk), (d.of_extend _ _).le⟩

/-- Every condition of C is the image of a condition of the iteration. -/
theorem restrict_onto : d.restrict.HasDenseImage :=
  fun c ↦ have ⟨w, q, h⟩ := d.onto c; ⟨(w, q), h.le⟩

/-- If every step has a largest condition, then C is an initial part of the iteration. -/
def initialPart (nil : ∀ k, V k) (top : ∀ k e x, (T.R k).le e x (nil k)) :
    InitialPart C T.toName.TwoStep where
  take := d.restrict
  put c := (d.base c, d.extend c nil)
  mono _ _ l := d.le_of (((d.of_extend _ _).trans_le l).trans_eq (d.of_extend _ _).symm) fun _ hk ↦
    (T.R _).le_of_eq ((d.extend_out hk).trans (d.extend_out hk).symm)
  read c := d.of_extend c nil
  above _ := d.le_of (d.of_extend _ nil).ge fun _ hk ↦ (d.extend_out hk).symm ▸ top _ _ _

/-- If names can be corrected at all steps outside D, then the iteration is covered by C and the
term forcings of these steps. -/
def cover [WellFoundedLT X] (rf : ∀ k ∉ D, (T.R k).CanCorrectNames) :
    CoveredIteration (∀ k : ↥Dᶜ, (T.R k).TermForcing) C T.toName.TwoStep :=
  -- The condition which belongs to a condition c of C and to conditions x of the term forcings.
  let join (x : ∀ k : ↥Dᶜ, (T.R k).TermForcing) (c : C) : ∀ k, V k := fun k ↦
    if h : k ∈ D then d.extend c (d.onto c).choose_spec.choose k else (x ⟨k, h⟩).val
  have out {x c k} (h : k ∉ D) : join x c k = (x ⟨k, h⟩).val := dite_eq_right h
  have of_join (x c) : d.of (d.base c) (join x c) = c :=
    (d.loc fun k hk ↦ dite_eq_left hk).trans (d.of_extend _ _)
  have below (w q) : (show T.toName.TwoStep from (d.base (d.of w q),
      join (fun k ↦ ⟨q k⟩) (d.of w q))) ≤ (w, q) :=
    d.le_of (of_join (fun k ↦ ⟨q k⟩) _).le fun _ hk ↦ (T.R _).le_of_eq (out (x := fun k ↦ ⟨q k⟩) hk)
  { onto := {
      toFun x := (d.base x.2, join x.1 x.2)
      mono x y l := d.le_of (((of_join _ _).trans_le l.2).trans_eq (of_join _ _).symm) fun k hk ↦ by
        rw [out hk, out hk]
        exact l.1 ⟨k, hk⟩ _
      lift x z l := by
        obtain ⟨⟨w, q⟩, a, _, _, b⟩ := exists_correction rf l
        exact ⟨(fun k ↦ ⟨q k⟩, d.of w q), ⟨fun k c ↦ (T.R k).trans (b k k.property c)
          ((T.R k).le_of_eq (out k.property)), (d.restrict.mono (a.trans l)).trans_eq
            (of_join _ _)⟩, (below w q).trans a⟩ }
    dense z := ⟨(fun k ↦ ⟨z.2 k⟩, d.of z.1 z.2), below z.1 z.2⟩
    restrict := d.restrict
    exactLow t c := of_join t c }

/-- Here the values at the steps outside D are those which are given by the term forcings. -/
theorem cover_onto [WellFoundedLT X] {rf : ∀ k ∉ D, (T.R k).CanCorrectNames} {x c} {k : X}
    (h : k ∉ D) : ((d.cover rf).onto (x, c)).2 k = (x ⟨k, h⟩).val := dite_eq_right h

section
variable (d : T.Description univ C) {B : Type u} [CompleteBooleanAlgebra B]

/-- If C describes all steps, then C and the iteration are the same as forcings. -/
theorem restrict_le_iff {z z' : T.toName.TwoStep} : d.restrict z ≤ d.restrict z' ↔ z ≤ z' :=
  d.le_iff.trans (and_congr_right' ⟨fun h k ↦ h k trivial, fun h k _ ↦ h k⟩)

/-- In this case a completion of C is also a completion of the iteration. -/
def completion (m : CompletionMap C B) : CompletionMap T.toName.TwoStep B where
  toFun z := m (d.restrict z)
  monotone' _ _ l := m.monotone (d.restrict.mono l)
  ne_bot' _ := m.ne_bot _
  exists_le_le_of_inf_ne_bot' _ _ h := by
    obtain ⟨c, a, b⟩ := m.inf_ne_bot_iff.mp h
    obtain ⟨w, q, rfl⟩ := d.onto c
    exact ⟨(w, q), d.restrict_le_iff.mp a, d.restrict_le_iff.mp b⟩
  exists_le' b h := by
    obtain ⟨c, l⟩ := m.exists_le h
    obtain ⟨w, q, rfl⟩ := d.onto c
    exact ⟨(w, q), l⟩

end

/-! ### Further steps as an iteration over C

Let C describe the steps in D, and let G be a set of other steps which see only what happens at the
steps in D and G. We show that the steps in G form an iteration with full support over C. What a
step in G sees is computed as follows: given a condition c of C and values at the steps in G, we
choose a condition of the whole iteration with these data, and we take what the step sees there. By
our hypothesis on G the choice does not matter.
-/

section
variable {d} (cl : ∀ k ∈ G, ∀ {w q q'}, (∀ i ∈ D ∪ G, q i = q' i) → T.see k w q = T.see k w q')

include cl in
/-- Let the condition of C which belongs to w and q lie below the one which belongs to w' and q',
and let q and q' have the same values in G. Then this comparison is true of what is seen at the
steps in G. -/
theorem see_mono {w w' : W} {q q' : ∀ k, V k} (h : d.of w q ≤ d.of w' q') (e : ∀ i ∈ G, q i = q' i)
    {k : X} (hk : k ∈ G) : T.see k w q ≤ T.see k w' q' := by
  have l := d.le_iff.mp h
  have on {i} (hi : i ∈ D) := D.piecewise_eq_of_mem q' q hi
  have off {i} (hi : i ∉ D) := D.piecewise_eq_of_notMem q' q hi
  rw [cl k hk (q := q') (q' := D.piecewise q' q) fun i hi ↦ (em (i ∈ D)).elim
    (fun hD ↦ (on hD).symm) fun hD ↦ ((off hD).trans (e i (hi.resolve_left hD))).symm]
  exact T.mono l.1 fun i _ ↦ (em (i ∈ D)).elim
    (fun hD ↦ (T.R i).trans (l.2 i hD) ((T.R i).le_of_eq (on hD).symm))
    fun hD ↦ (T.R i).le_of_eq (off hD).symm

variable (nil : ∀ k, V k) (dis : ∀ k ∈ G, k ∉ D)

omit [Preorder W] [LinearOrder X] in
/-- The function which is given by x at the steps in G. -/
def spread (x : ∀ k : G, V k) (k : X) : V k := if h : k ∈ G then x ⟨k, h⟩ else nil k

include dis in
/-- If the other values are given by a function on G, then they are kept at the steps in G. -/
theorem extend_at {c : C} {x : ∀ k : G, V k} {k : X} (hk : k ∈ G) :
    d.extend c (spread nil x) k = x ⟨k, hk⟩ := (d.extend_out (dis k hk)).trans (dite_eq_left hk)

variable (d G) in
/-- The steps in G, as an iteration over C. Here we suppose that what they see depends only on the
steps in D and G. -/
def over : FullSupportIteration C G fun k ↦ V k where
  F k := T.F k
  R k := T.R k
  see k c x := T.see k (d.base c) (d.extend c (spread nil x))
  loc k c x x' h := T.loc k _ _ _ fun i hi ↦ by
    by_cases hG : i ∈ G
    · exact (extend_at nil dis hG).trans ((h ⟨i, hG⟩ hi).trans (extend_at nil dis hG).symm)
    by_cases hD : i ∈ D
    · exact (D.piecewise_eq_of_mem _ _ hD).trans (D.piecewise_eq_of_mem _ _ hD).symm
    exact ((d.extend_out hD).trans (dite_eq_right hG)).trans
      ((d.extend_out hD).trans (dite_eq_right hG)).symm
  mono {k c c' x x'} l h := by
    have l := d.le_iff.mp (((d.of_extend c (spread nil x)).trans_le l).trans_eq
      (d.of_extend c' (spread nil x')).symm)
    refine T.mono l.1 fun i hi ↦ ?_
    by_cases hG : i ∈ G
    · rw [extend_at nil dis hG, extend_at nil dis hG]
      exact h ⟨i, hG⟩ hi
    by_cases hD : i ∈ D
    · exact l.2 i hD
    exact (T.R i).le_of_eq (((d.extend_out hD).trans (dite_eq_right hG)).trans
      ((d.extend_out hD).trans (dite_eq_right hG)).symm)
  lift {k c x e} l := by
    obtain ⟨w, hw, q, h, k'⟩ := T.lift l
    have see (i : G) := see_mono cl (d.of_extend (d.of w q) (spread nil fun i : G ↦ q i)).le
      (fun _ hi ↦ extend_at nil dis hi) i.property
    exact ⟨d.of w q, (d.le_iff.mpr ⟨hw, fun i _ ↦ h i⟩).trans_eq (d.of_extend _ _), fun i ↦ q i,
      fun i ↦ (T.R i).trans ((T.R i).mono (see i) (h i)) ((T.R i).le_of_eq
        (extend_at nil dis i.property)), (see k).trans k'⟩

variable (d G) in
/-- It describes the steps in G. -/
def overFurther : d.Further G (d.over G cl nil dis).toName where
  of q k := q k
  loc e := funext fun k ↦ e k k.property
  le_iff {w q _} :=
    have e := d.of_extend (d.of w q) (spread nil fun i : G ↦ q i)
    ⟨fun h k hk ↦ (T.R k).mono (see_mono cl e.ge (fun _ hi ↦
      (extend_at nil dis (x := fun i : G ↦ q i) hi).symm) hk)
      (h ⟨k, hk⟩), fun h k ↦ (T.R k).mono (see_mono cl e.le (fun _ hi ↦ extend_at nil dis hi)
        k.property) (h k k.property)⟩
  onto y := ⟨spread nil y, funext fun k ↦ dite_eq_left k.property⟩

variable (d G) in
/-- Let P be a factor of C, and suppose that what a step in G sees determines the condition of P. If
all steps in G have lower bounds, for fewer than κ requests over P, then so has the iteration of
these steps. -/
theorem over_hasLowerBounds [WellFoundedLT X] {κ : Cardinal.{u}} {P : Type u} [Preorder P]
    {π : Projection C P} (π' : ∀ k : G, Projection (T.F k) P)
    (fac : ∀ (k : G) w q, π' k (T.see k w q) = π (d.of w q))
    (h : ∀ k : G, HasLowerBounds κ (π' k) (T.R k)) :
    HasLowerBounds κ π (d.over G cl nil dis).toName :=
  hasLowerBounds (fun k c _ ↦ (fac k _ _).trans (congrArg π (d.of_extend c _))) (fun k ↦ nil k) h

end

end Description

/-! ### Uniform comparison

Suppose that at every step k an initial part of what k sees is given, and that the conditions of the
iteration are also compared uniformly, that is, by means of these initial parts only. For some steps
this makes no difference. A set of such steps has the same descriptions with respect to both
orderings.
-/

/-- Suppose that a step in D sees nothing which uniform comparison ignores. Then what describes the
steps in D with respect to the actual comparison also describes them with respect to the uniform
one. -/
def Description.uniform [WellFoundedLT X] {F' : X → Type u} [∀ k, Preorder (F' k)]
    {e : ∀ k, InitialPart (F' k) (T.F k)} {rf : ∀ k, (T.R k).CanCorrectNames} {C : Type u}
    [Preorder C] (d : T.Description D C) (h : ∀ k ∈ D, ∀ c, (e k).put ((e k).take c) ≤ c) :
    (T.uniform e rf).Description D C where
  of := d.of
  loc := d.loc
  le_iff := d.le_iff.trans (and_congr_right' (forall₂_congr fun k hk ↦
    ⟨(T.R k).mono (h k hk _), (T.R k).mono ((e k).above _)⟩))
  onto := d.onto

/-! ### One more step

To an iteration with full support we may add one more step, which is defined over the whole
iteration. Descriptions of the old steps remain valid. If C describes all of them, and if the last
step is given by a C-name, then this name describes the last step.
-/

section
variable {Z : Type u}

/-- The conditions of all steps, together with one more step. -/
def WithLast (V : X → Type u) (Z : Type u) : WithTop X → Type u
  | ⊤ => Z
  | (k : X) => V k

/-- The partial orderings over which the steps are defined, with one more step. -/
def SeesWithLast (T : FullSupportIteration W X V) : WithTop X → Type u
  | ⊤ => T.toName.TwoStep
  | (k : X) => T.F k

/-- The orderings of these partial orderings. -/
instance : ∀ k, Preorder (SeesWithLast T k)
  | ⊤ => inferInstanceAs (Preorder T.toName.TwoStep)
  | (k : X) => T.ord k

/-- An iteration with one more step at the end. This step is a name over all the others. -/
def snoc (T : FullSupportIteration W X V) (L : PosetName T.toName.TwoStep Z) :
    FullSupportIteration W (WithTop X) (WithLast V Z) where
  F := SeesWithLast T
  R
    | ⊤ => L
    | (k : X) => T.R k
  see
    | ⊤, w, q => (w, fun k ↦ q (k : WithTop X))
    | (k : X), w, q => T.see k w fun k ↦ q (k : WithTop X)
  loc
    | ⊤, _, _, _, h => Prod.ext rfl (funext fun k ↦ h k (WithTop.coe_lt_top k))
    | (_ : X), w, _, _, h => T.loc _ w _ _ fun i hi ↦ h i (WithTop.coe_lt_coe.mpr hi)
  mono {k} := match k with
    | ⊤ => fun l h ↦ ⟨l, fun k ↦ h k (WithTop.coe_lt_top k)⟩
    | (_ : X) => fun l h ↦ T.mono l fun i hi ↦ h i (WithTop.coe_lt_coe.mpr hi)
  lift {k _ q e} := match k with
    | ⊤ => fun l ↦ ⟨e.1, l.1, fun | ⊤ => q ⊤ | (k : X) => e.2 k,
        fun | ⊤ => L.refl _ _ | (k : X) => l.2 k, le_rfl⟩
    | (_ : X) => fun l ↦ by
      obtain ⟨w', hw, q', h, k'⟩ := T.lift l
      exact ⟨w', hw, fun | ⊤ => q ⊤ | (k : X) => q' k,
        fun | ⊤ => L.refl _ _ | (k : X) => h k, k'⟩

variable {C : Type u} [Preorder C]

/-- What describes some steps of the iteration also describes them if there is one more step. -/
def Description.snoc (d : T.Description D C) (L : PosetName T.toName.TwoStep Z) (z : Z) :
    (T.snoc L).Description ((↑) '' D) C where
  of w q := d.of w fun k ↦ q (k : WithTop X)
  loc e := d.loc fun k hk ↦ e k ⟨k, hk, rfl⟩
  le_iff := d.le_iff.trans (and_congr_right'
    ⟨fun h _ ⟨k, hk, e⟩ ↦ e ▸ h k hk, fun h k hk ↦ h k ⟨k, hk, rfl⟩⟩)
  onto c := by
    obtain ⟨w, q, h⟩ := d.onto c
    exact ⟨w, fun | ⊤ => z | (k : X) => q k, h⟩

/-- Let C describe all steps, and let the last step be given by a name R over C. Then C ∗ R
describes the iteration with this step. -/
def Description.snocAll (d : T.Description univ C) (R : PosetName C Z) :
    (T.snoc (R.pull d.restrict)).Description univ R.TwoStep where
  of w q := (d.of w fun k ↦ q (k : WithTop X), q ⊤)
  loc e := Prod.ext (d.loc fun k _ ↦ e k trivial) (e ⊤ trivial)
  le_iff := (and_congr_left' d.le_iff).trans ⟨fun ⟨⟨l, h⟩, h'⟩ ↦ ⟨l, fun
    | ⊤ => fun _ ↦ h' | (k : X) => fun _ ↦ h k trivial⟩,
      fun ⟨l, h⟩ ↦ ⟨⟨l, fun k _ ↦ h k trivial⟩, h ⊤ trivial⟩⟩
  onto := by
    rintro ⟨c, z⟩
    obtain ⟨w, q, rfl⟩ := d.onto c
    exact ⟨w, fun | ⊤ => z | (k : X) => q k, rfl⟩

end

end FullSupportIteration

end TreeProperty
