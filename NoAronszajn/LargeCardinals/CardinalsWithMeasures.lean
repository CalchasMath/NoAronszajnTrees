module

public import NoAronszajn.LargeCardinals.Measures
public import NoAronszajn.LargeCardinals.VopenkaPrinciple

/-!
# Cardinals with Menas functions

How can we use a supercompact cardinal if we never leave the ground model? No elementary embedding
of the universe into an inner model occurs in this proof. What we use instead are the ultrafilters
from which such an embedding would be constructed. Let ξ be an inaccessible cardinal, and let f be a
function which assigns to every ordinal a < ξ a cardinal less than ξ. For a set X consider the pairs
(a,x) of an ordinal a < ξ and a set x ⊆ X with at most f(a) elements. Say that f *anticipates* X if
there is a ξ-complete ultrafilter on the set of these pairs which is fine and normal for the
ordinals a and for the sets x (LargeCardinals/Measures). If j is the embedding which belongs to the
ultrafilter, then this means that the set of all j(x), for x in X, belongs to the target model, and
that it has at most j(f)(ξ) elements there.

The hypothesis on the cardinals ξ in all later parts is that one and the same function f anticipates
all sets X of size less than T. So ξ is λ-supercompact for all λ < T, and moreover f tells us how
large the forcings may be which come after ξ. Functions of this kind are called Menas functions. By
a theorem of Menas every supercompact cardinal has such a function, but we do not need to know this.
In this chapter we show that below a Vopěnka cardinal T there are arbitrarily large inaccessible
cardinals with Menas functions.

**The idea.** By recursion on the cardinal t < T we choose a set X(t) of size less than T such that
X(t) is not anticipated by the function which sends a < t to the size of X(|a|). If there is no such
set, then X(t) is a set with one element. Suppose that the theorem fails. Then there is always such
a set, for all inaccessible cardinals t above some bound for which the function has values less than
t. We apply Vopěnka's principle for families of types. It gives us an inaccessible cardinal t and an
embedding j from the types at t to those at a larger cardinal r.

Now we define an ultrafilter in the usual way. Consider the pairs at t, and let s be the pair at r
which consists of the ordinal t and of the set of all j(x), for x in X(t). This set has at most as
many elements as X(t), and so s is indeed one of the pairs at r. We say that a set A of pairs at t
has measure one if s ∈ j(A). This gives an ultrafilter. It is fine and normal, because the first
component of s is the set of all j(a), for a < t, and the second one is the set of all j(x), for x
in X(t). And it is t-complete, because an intersection of fewer than t sets is defined from a
sequence whose length is not moved by j. So X(t) is anticipated, and this contradicts its choice.

## Main definitions

* `MeasureBase.family`: the base types and the constants to which we apply Vopěnka's principle.

## Main results

* `exists_anticipatesBelow`: below a Vopěnka cardinal T there are arbitrarily large inaccessible
  cardinals with a function which anticipates all sets of size less than T.
-/

@[expose] public section

open Cardinal Order Set NoAronszajn
open scoped Classical
universe u
noncomputable section

namespace TreeProperty

/-! ### The base types and the constants

For every cardinal t a set X(t) is given. The base types at t are X(t) and the set of the pairs. As
constants we take the operations on sets of pairs which we need in order to verify the properties of
the measure.
-/

/-- The names of the base types: a set X(t), and the set of pairs on which the measure will live. -/
inductive MeasureBase : Type u
  | points | pairs
  deriving Fintype

/-- The names of the constants. -/
inductive MeasureConstant : Type
  | all | compl | inter | below
  | contains (i : Bool) | chooses (i : Bool) | fibre (i : Bool)
  deriving Fintype

variable (X : Cardinal.{u} → Type u)

/-- The pairs of an ordinal a < t and a subset of X(t) which has at most as many elements as the set
X(|a|). -/
abbrev Pair (t : Cardinal.{u}) : Type u :=
  {p : Idx t × Set (X t) // #p.2 ≤ #(X p.1.toOrd.val.card)}

namespace MeasureBase
open SimpleType

/-- The base types at t. -/
def El (t : Cardinal.{u}) : MeasureBase.{u} → Type u
  | points => X t
  | pairs => Pair X t

/-- The type of the ordinals, and the type of the elements of X(t). -/
def kind : Bool → SimpleType MeasureBase.{u}
  | true => .ordinal
  | false => .base points

/-- For a pair (a,x) the set of all ordinals below a, and the set x. -/
def seen (t : Cardinal.{u}) : ∀ i : Bool, Pair X t → Set ((kind i).El t (El X t))
  | true => fun z ↦ (Iio z.val.1 : Set (Idx t))
  | false => fun z ↦ z.val.2

/-- The type of the sets of pairs. -/
abbrev sets : SimpleType MeasureBase.{u} := .set (.base pairs)

/-- The base types and the constants: the set of all pairs; complements and intersections of sets of
pairs; the intersection of the sets g β for β < α; and for both kinds of elements the set of all z
at which x is seen, the set of all z at which f(z) is seen, and the set of all z with f(z) = x. -/
def family (E : Cardinal.{u} → Prop) : Family E where
  ι := MeasureBase
  X t _ := El X t
  K := ULift MeasureConstant
  type k := match k.down with
    | .all => sets
    | .compl => .fn sets sets
    | .inter => .fn sets (.fn sets sets)
    | .below => .fn (.fn .ordinal sets) (.fn .ordinal sets)
    | .contains i => .fn (kind i) sets
    | .chooses i => .fn (.fn (.base pairs) (kind i)) sets
    | .fibre i => .fn (.fn (.base pairs) (kind i)) (.fn (kind i) sets)
  val t _ k := match k with
    | ⟨.all⟩ => (univ : Set (Pair X t))
    | ⟨.compl⟩ => fun A : Set (Pair X t) ↦ Aᶜ
    | ⟨.inter⟩ => fun A B : Set (Pair X t) ↦ A ∩ B
    | ⟨.below⟩ => fun (g : t.ord.ToType → Set (Pair X t)) α ↦ {z | ∀ β < α, z ∈ g β}
    | ⟨.contains i⟩ => fun x ↦ {z : Pair X t | x ∈ seen X t i z}
    | ⟨.chooses i⟩ => fun f ↦ {z : Pair X t | f z ∈ seen X t i z}
    | ⟨.fibre _⟩ => fun f x ↦ {z : Pair X t | f z = x}

end MeasureBase

/-! ### The measure

The measure consists of all sets A of pairs such that the pair of the ordinal t and of the set of
the images of all elements of X(t) belongs to j(A).
-/

open MeasureBase in
variable {X} in
/-- Let j be an embedding from t to r which respects the constants. Then the function which sends a
to the size of X(|a|) anticipates X(t). -/
theorem exists_anticipates_of_typeEmbedding {E : Cardinal.{u} → Prop} {t r : Cardinal.{u}}
    {ht : E t} {hr : E r} (tr : t < r)
    (j : TypeEmbedding t r ((family X E).X t ht) ((family X E).X r hr))
    (h : ∀ k, j.map ((family X E).val t ht k) = (family X E).val r hr k) {f : SizeFunction t}
    (hf : ∀ a, f.bound a = #(X a.toOrd.val.card)) :
    ∃ (Z : Type u) (U : Measure t Z) (a : Z → Idx t) (b : Z → Set (X t)),
      Anticipates U f (X t) a b := by
  let m : Set (Pair X t) → Set (Pair X r) := j.map (σ := sets)
  let top : Idx r := .mk ⟨t.ord, ord_lt_ord.mpr tr⟩
  -- The seed consists of the ordinal t and of the set of the images of all elements of X(t).
  let seed : Pair X r := ⟨(top, range (j.map (σ := .base .points))), mk_range_le.trans_eq
    (congrArg (fun c ↦ #(X c)) (by simp [top]))⟩
  have hs : ∀ i, seen X r i seed = range (j.map (σ := kind i))
    | false => rfl
    | true => Set.ext fun (y : Idx r) ↦ by
      change y < top ↔ ∃ β, j.map (σ := .ordinal) β = y
      refine ⟨fun l ↦ ?_, ?_⟩
      · have l : y.toOrd.val < t.ord := by simpa [top] using toOrd_lt.mpr l
        exact ⟨.mk ⟨_, l⟩, Ordinal.ToType.mk.symm.injective (Subtype.ext
          ((j.map_ordinal _).trans (by simp)))⟩
      rintro ⟨β, rfl⟩
      refine toOrd_lt.mp ((j.map_ordinal β).trans_lt (β.toOrd.property.trans_eq ?_))
      simp [top]
  let U : Measure t (Pair X t) := {
    filter := .ofComplNotMemIff {
      sets := {A | seed ∈ m A}
      univ_sets := eq_univ_iff_forall.mp (h ⟨.all⟩) seed
      sets_of_superset := fun {A B} k l ↦ by
        rw [← inter_eq_left.mpr l] at k
        exact ((j.map_two (h ⟨.inter⟩) A B).le k).2
      inter_sets := fun {A B} k l ↦ (j.map_two (h ⟨.inter⟩) A B).ge ⟨k, l⟩ } fun A ↦ by
        change seed ∉ m Aᶜ ↔ seed ∈ m A
        rw [show m Aᶜ = (m A)ᶜ from j.map_one (h ⟨.compl⟩) A, mem_compl_iff, not_not]
    complete := fun {J} hJ {A} hA ↦ by
      -- We enumerate the index set J by the ordinals below some α < t. The value of the sequence g
      -- at β ≥ α does not matter.
      obtain ⟨α, i, onto⟩ := TypeEmbedding.exists_enumeration hJ
      let g (β : t.ord.ToType) : Set (Pair X t) := {z | ∀ l : β < α, A (i ⟨β, l⟩) z}
      have hg (β) : seed ∈ m (g β) := by
        by_cases l : β < α
        · exact (show g β = {z | A (i ⟨β, l⟩) z} by simp [g, l]) ▸ hA _
        exact (show g β = Set.univ by simp [g, l]) ▸ eq_univ_iff_forall.mp (h ⟨.all⟩) seed
      have k : seed ∈ m {z | ∀ β < α, z ∈ g β} := (j.map_two (h ⟨.below⟩) g α).ge fun β hβ ↦ by
        obtain ⟨β, _, rfl⟩ := j.lt_map_ordinal.mp hβ
        exact (j.map_app (σ := .ordinal) (τ := sets) g β).le (hg β)
      refine Filter.mem_of_superset (x := {z | ∀ β < α, z ∈ g β}) k fun z hz x ↦ ?_
      obtain ⟨β, rfl⟩ := onto x
      exact hz β.val β.property β.property }
  have normal (i) : IsNormalFineFor U (seen X t i) := by
    refine ⟨fun x ↦ (j.map_one (h ⟨.contains i⟩) x).ge ?_, fun R hR ↦ ?_⟩
    · change j.map x ∈ seen X r i seed
      exact hs i ▸ ⟨x, rfl⟩
    have _ : Nonempty ((kind i).El t (El X t)) := let ⟨_, x, _⟩ := hR.exists; ⟨x⟩
    obtain ⟨g, hg⟩ := hR.choice
    obtain ⟨x, hx⟩ := (hs i).le ((j.map_one (h ⟨.chooses i⟩) g).le (hg.mono fun _ k ↦ k.1))
    refine ⟨x, ?_⟩
    filter_upwards [hg, (j.map_two (h ⟨.fibre i⟩) g x).ge hx.symm] with z k (e : g z = x)
    exact e ▸ k.2
  exact ⟨_, U, fun z ↦ z.val.1, fun z ↦ z.val.2, normal true, normal false, fun z ↦
    z.property.trans_eq (hf _).symm⟩

/-! ### The theorem

Suppose that above some b < T there is no cardinal t as we want it. Then every function on t fails
to anticipate some set. We choose such sets by recursion, we take them as base types, and Vopěnka's
principle gives an embedding which shows that one of these functions does anticipate its set.
-/

/-- Let T be a Vopěnka cardinal. Above every b < T there is an inaccessible cardinal t < T with a
function which anticipates all sets of size less than T. -/
theorem exists_anticipatesBelow {T b : Cardinal.{u}} (v : IsVopenka T) (hb : b < T) :
    ∃ t, b < t ∧ t < T ∧ t.IsInaccessible ∧ ∃ f : SizeFunction t, f.AnticipatesBelow T := by
  by_contra! none
  -- By recursion we choose X(t) such that the function a ↦ |X(|a|)| does not anticipate X(t), if
  -- there is such a set.
  let R (t : Cardinal.{u}) (X : ∀ s < t, Type u) (Y : Type u) : Prop := #Y < T ∧
    ∃ f : SizeFunction t, (∀ a, f.bound a = #(X _ (lt_ord.mp a.toOrd.property))) ∧
      ¬∃ (Z : Type u) (U : Measure t Z) (a : Z → Idx t) (b : Z → Set Y), Anticipates U f Y a b
  let step (t : Cardinal.{u}) (X : ∀ s < t, Type u) : Type u :=
    if h : ∃ Y, R t X Y then h.choose else PUnit
  let X : Cardinal.{u} → Type u := wellFounded_lt.fix step
  have eq (t) : X t = step t fun s _ ↦ X s := wellFounded_lt.fix_eq step t
  have hX (t) : #(X t) < T := by
    rw [eq]
    unfold step
    split
    next h => exact h.choose_spec.1
    exact mk_punit.trans_lt (one_lt_aleph0.trans v.1.aleph0_lt)
  have small (t : Cardinal.{u}) (ht : t < T) : ∀ i, #(MeasureBase.El X t i) < T
    | .points => hX t
    | .pairs => by
      refine (mk_subtype_le _).trans_lt ?_
      rw [mk_prod, lift_id, lift_id, mk_ord_toType, mk_set]
      exact mul_lt_of_lt v.1.aleph0_lt.le ht (v.1.isStrongLimit.isStrongPrelimit (hX t))
  obtain ⟨t, r, ht, hr, bt, tr, rT, big, _, j, h⟩ := exists_typeEmbedding v
    (MeasureBase.family X fun t ↦ ∀ s < t, #(X s) < t)
    ((mk_lt_aleph0 (α := MeasureBase)).trans v.1.aleph0_lt)
    ((mk_lt_aleph0 (α := ULift MeasureConstant)).trans v.1.aleph0_lt) (fun t _ i l ↦ small t l i)
    (F := fun t ↦ #(X t)) (fun t _ ↦ hX t) hb fun _ _ _ _ c ↦ c
  -- By assumption X(t) is not anticipated. But the embedding gives us a measure.
  let f : SizeFunction t :=
    ⟨fun a ↦ #(X a.toOrd.val.card), fun a ↦ ht _ (lt_ord.mp a.toOrd.property)⟩
  have ex := none t bt (tr.trans rT) big f
  unfold SizeFunction.AnticipatesBelow at ex
  push Not at ex
  obtain ⟨Y, hY, no⟩ := ex
  have ex : ∃ Y, R t (fun s _ ↦ X s) Y := ⟨Y, hY, f, fun _ ↦ rfl, by push Not; exact no⟩
  have e : X t = ex.choose := (eq t).trans (dite_eq_left ex)
  obtain ⟨_, g, hg, no⟩ := ex.choose_spec
  exact no (e ▸ exists_anticipates_of_typeEmbedding tr j h hg)

end TreeProperty
