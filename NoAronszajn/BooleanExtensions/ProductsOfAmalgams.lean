module

public import NoAronszajn.BooleanExtensions.GoodLimits

/-!
# The next stage as a product of amalgams

We are given a stage X over B and a set of old conditions of the terminal forcing, and we want to
find a next stage Y which contains all of them. In the preceding chapter we have formed the amalgam
of an old condition with an extension of B. For Y we take the product of all these amalgams. In this
product each old condition is used at many coordinates. This is necessary because the homomorphism
from Y back to X has to be onto, and it has to be fine and normal with respect to a set H; the
reader should think of the cardinal λ in P_κ(λ). So a coordinate consists of an old condition
together with a small subset s of H and a table t. The generic object for the product chooses one
coordinate, and the set s of this coordinate is the set x ⊆ H which we met in
BooleanExtensions/InverseSystems. The table is a set of pairs (u,e) of an element u of the old
condition and a function e on s. It allows us to code the elements of X by functions on H. The
tables are there in order to make the homomorphism onto.

What do we need in order to continue an inverse system in this way? We need a homomorphism F from Y
back to X, a κ-complete measure, for which the step from X to Y is as required in
BooleanExtensions/InverseSystems. Suppose that F is fine and normal with respect to H. In this
chapter we prove that all the other requirements come for free. The construction of F, by means of
an elementary embedding, is the subject of TerminalForcing/OneStep and of the two chapters after it.

**The idea.** The reader should think of an element of the product as a function on the coordinates,
and of F as a measure which lives on the set of coordinates. A coordinate carries a subset s of H of
size less than κ. Fineness says that, for each i in H, almost every coordinate satisfies i ∈ s. Why
does κ become singular in the inverse limit? For each i the complement of "i ∈ s" has measure zero.
But if we take κ many indices i, then these complements cover everything, because no s has κ many
elements. And why is |H| collapsed? Because every s can be enumerated by ordinals below κ.

There are not too many coordinates. If |H| is inaccessible, then H has at most |H| subsets s of size
less than κ, and there are fewer than κ tables for each of them. Hence the product is centered over
B by at most |H| filters, if there are at most |H| old conditions.

## Main definitions

* `Arm`: an old condition over the new base, together with its amalgam.
* `Arm.Sheet`, `Arm.Coordinate`, `Arm.Product`: the coordinates and the product.
* `Arm.base`, `Arm.atTag`, `Arm.answer`, `Arm.gather`: the operations of the product.

## Main results

* `Arm.card_coordinate_le`: if |H| is inaccessible and there are at most |H| old conditions, all of
  them small, then there are at most |H| coordinates.
* `Arm.isLegalStep`: the product, with a homomorphism F which is fine and normal, is as required for
  a step.
* `Arm.isStageFor`: the product is as required of a stage if all its factors are good.
-/

@[expose] public section

open Cardinal Order
universe u
noncomputable section

namespace TreeProperty
open StageMaps

/-! ### The product

An `Arm` consists of an old condition Q over V, of the homomorphism from V to the new base B, and of
an algebra D over B and over Q; the reader should think of an amalgam. Let a family of arms be
given. A coordinate of the product is a triple (y,s,t) of an index y, a subset s of H whose size is
at most the length of the old condition, and a table t. The factor at (y,s,t) is the algebra D which
belongs to y. On the product we shall use four operations: the homomorphism `base` from B; the
element `atTag h` which says that h belongs to s; the element `answer c` which the table assigns to
a function c : H → B; and the diagonal union `gather g` of a family g which is indexed by H, that
is, the join of all `atTag h ⊓ g h`. An embedding with critical point κ sends a product at κ to a
product at a larger cardinal, and it respects these operations; see
TerminalForcing/ActionOfAnEmbedding.
-/

/-- An old condition Q over V together with an algebra D over the new base B and over Q. The size of
the subsets of H at this condition is bounded by the length of the condition. -/
structure Arm (B : Type u) [CompleteBooleanAlgebra B] where
  V : Type u
  Q : Type u
  D : Type u
  [algV : CompleteBooleanAlgebra V]
  [algQ : CompleteBooleanAlgebra Q]
  [algD : CompleteBooleanAlgebra D]
  β : CompleteLatticeHom V B
  L : CompleteLatticeHom B D
  J : CompleteLatticeHom Q D
  length : Cardinal.{u}

namespace Arm
attribute [instance] algV algQ algD
variable {B Y : Type u} [CompleteBooleanAlgebra B]

/-- A pair (s,t) of a subset of H, called the trace, and a table. -/
structure Sheet (a : Arm B) (H : Type u) where
  trace : Set H
  short : #trace ≤ a.length
  table : Set (a.Q × (trace → a.V))

open scoped Classical in
/-- The element of D which the table assigns to a function c from H to B: the join over all pairs
(u,e) in the table of the image of u, cut down to the part of B on which c agrees with e. -/
def Sheet.decode {a : Arm B} {H : Type u} (z : a.Sheet H) (c : H → B) : a.D :=
  ⨆ u : z.table, a.L (⨅ h : z.trace, bihimp (c h) (a.β (u.val.2 h))) ⊓ a.J u.val.1

variable (A : Y → Arm B) (H : Type u)

/-- The coordinates (y,s,t) of the product. -/
abbrev Coordinate := Σ y, (A y).Sheet H

/-- The product over all coordinates. -/
abbrev Product := ∀ z : Coordinate A H, (A z.1).D

/-- The diagonal homomorphism from B to the product. -/
def base : CompleteLatticeHom B (Product A H) where
  toFun b z := (A z.1).L b
  map_sSup' s := by
    funext z
    simp only [iSup_image, sSup_eq_iSup, iSup_apply, map_iSup]
  map_sInf' s := by
    funext z
    simp only [iInf_image, sInf_eq_iInf, iInf_apply, map_iInf]

open scoped Classical in
/-- The Boolean value of the statement that h belongs to s: it is 1 at the coordinates with h ∈ s,
and 0 at all others. -/
def atTag (h : H) : Product A H := fun z ↦ if h ∈ z.2.trace then ⊤ else ⊥

/-- The element of the product which the tables assign to a function from H to B. -/
def answer (c : H → B) : Product A H := fun z ↦ z.2.decode c

/-- The diagonal union of the family g: the join of the elements `atTag h ⊓ g h`. -/
def gather (g : H → Product A H) : Product A H := ⨆ h, atTag A H h ⊓ g h

variable {A H}

/-- The projection of the product to the coordinate z, a complete homomorphism. -/
def atCoordinate (z : Coordinate A H) : CompleteLatticeHom (Product A H) (A z.1).D where
  toFun x := x z
  map_sSup' s := by simp only [sSup_apply, sSup_image, iSup_subtype]
  map_sInf' s := by simp only [sInf_apply, sInf_image, iInf_subtype]

/-- This projection is surjective. -/
theorem atCoordinate_surjective (z : Coordinate A H) :
    Function.Surjective (atCoordinate (A := A) z) := by
  classical
  exact fun q ↦ ⟨fun i ↦ if h : z = i then h ▸ q else ⊤, dite_eq_left rfl⟩

/-! ### The number of coordinates

A coordinate consists of an old condition, a subset of H of size less than κ, and a table. If |H| is
inaccessible, then there are at most |H| such subsets, and for each of them there are fewer than κ
tables.
-/

/-- The requirements on the size of an old condition with its amalgam: the length is infinite and
less than κ, the algebras V and Q have fewer than κ elements, and the quotient D/B has a dense
subset of size at most τ. -/
structure IsSmall (a : Arm B) (κ τ : Cardinal.{u}) : Prop where
  inf : ℵ₀ ≤ a.length
  length_lt : a.length < κ
  mk_V_lt : #a.V < κ
  mk_Q_lt : #a.Q < κ
  dense : HasDenseSubset a.L τ

variable {κ δ ξ : Cardinal.{u}}

/-- Let κ ≤ |H| be a strong limit cardinal and let |H| be inaccessible. Then at most |H| coordinates
belong to a given old condition, if it is small. -/
theorem card_sheet_le {a : Arm B} (k : κ.IsStrongLimit) (u : κ ≤ #H) (h : (#H).IsInaccessible)
    (r : a.IsSmall κ #H) : #(a.Sheet H) ≤ #H := by
  have inf := r.inf.trans r.length_lt.le
  let Z := {v : Set H // #v < #H}
  -- A coordinate for a given old condition is determined by its subset of H and its table.
  let f (s : a.Sheet H) : Σ z : {z : Z // #z.val ≤ a.length}, Set (a.Q × (z.val.val → a.V)) :=
    ⟨⟨⟨s.trace, s.short.trans_lt (r.length_lt.trans_le u)⟩, s.short⟩, s.table⟩
  have inj : Function.Injective f := by
    rintro ⟨s, _, t⟩ ⟨s', _, t'⟩ e
    obtain rfl : s = s' := congrArg (fun x ↦ x.1.val.val) e
    obtain rfl : t = t' := eq_of_heq (Sigma.mk.inj e).2
    rfl
  refine (mk_le_of_injective inj).trans (sigma_bound h.aleph0_lt.le
    ((mk_subtype_le _).trans (small_subsets h le_rfl)) fun z ↦ ?_)
  -- For a fixed subset there are fewer than κ tables.
  have l : #(z.val.val → a.V) < κ := by
    rw [mk_arrow, lift_id, lift_id]
    exact strong_power_small inf k r.mk_V_lt (z.property.trans_lt r.length_lt)
  rw [mk_set]
  refine ((k.isStrongPrelimit ?_).le.trans u)
  rw [mk_prod, lift_id, lift_id]
  exact mul_lt_of_lt inf r.mk_Q_lt l

/-- Let κ ≤ |H| be a strong limit cardinal and let |H| be inaccessible. If there are at most |H| old
conditions, all of them small, then there are at most |H| coordinates. -/
theorem card_coordinate_le (k : κ.IsStrongLimit) (u : κ ≤ #H) (h : (#H).IsInaccessible)
    (n : #Y ≤ #H) (r : ∀ y, (A y).IsSmall κ #H) : #(Coordinate A H) ≤ #H :=
  sigma_bound h.aleph0_lt.le n fun y ↦ card_sheet_le k u h (r y)

/-- In this situation the product is centered over B by at most |H| filters, all of them κ-complete.
-/
theorem exists_centering (h : ℵ₀ ≤ #H) (few : #(Coordinate A H) ≤ #H)
    (r : ∀ y, (A y).IsSmall κ #H) :
    ∃ (T : Type u) (E : Centering B (Product A H) T),
      #T ≤ #H ∧ E.hom = base A H ∧ E.IsComplete κ := by
  choose U f l s using fun y ↦ (r y).dense
  exact ⟨_, Centering.ofComponents (base A H) (fun z ↦ (atCoordinate z).toBoundedLatticeHom)
      (fun z ↦ .ofDenseSubset _ (f z.1) (s z.1)) (fun _ _ ↦ rfl)
      fun x n ↦ by by_contra! k; exact n (funext k),
    sigma_bound h few fun z ↦ l z.1, rfl,
    Centering.ofComponents_isComplete _ _ _ _ _ (fun z _ _ f ↦ map_iInf (atCoordinate z) f)
      fun z ↦ Centering.ofDenseSubset_isComplete _ _ (s z.1) _⟩

/-! ### The step is as required

Every coordinate carries a subset of H, which we enumerate by ordinals below κ. For fixed b the
statements "i is the b-th element of the set" form a disjoint family in the product. And since no
such subset contains κ many given indices, the complements of κ many statements "i belongs to the
set" cover 1.
-/

open scoped Classical in
/-- The product is as required for the next stage. Let κ ≤ |H|, let there be at most |H|
coordinates, and let the old conditions be small. Let F be a homomorphism from the product to the
stage C which is fine and normal for the statements "i belongs to the set". Then F satisfies all the
requirements in `StageSystem.IsLegalStep`. -/
theorem isLegalStep (u : κ ≤ #H) (h : ℵ₀ ≤ #H) (few : #(Coordinate A H) ≤ #H)
    (r : ∀ y, (A y).IsSmall κ #H) {C : StageSystem.Stage B}
    {F : BoundedLatticeHom (Product A H) C.C} (n : IsFineNormal F (atTag A H)) :
    StageSystem.IsLegalStep κ H C ⟨Product A H, base A H⟩ F where
  frame := exists_centering h few r
  vanishes := by
    obtain ⟨e⟩ := (mk_ord_toType κ).le.trans u
    refine ⟨fun i ↦ (atTag A H (e i))ᶜ, top_unique fun z ↦ ?_, fun i ↦ ?_⟩
    · -- None of the sets contains all of κ many indices.
      obtain ⟨i, h⟩ : ∃ i, e i ∉ z.2.trace := by
        by_contra! k
        have u := mk_le_of_injective (f := fun i ↦ (⟨e i, k i⟩ : z.2.trace))
          (fun _ _ h ↦ e.injective (congrArg Subtype.val h))
        exact (z.2.short.trans_lt (r z.1).length_lt).not_ge ((mk_ord_toType κ).ge.trans u)
      simpa [atTag, h] using (le_iSup (fun i ↦ (atTag A H (e i))ᶜ) i) z
    · rw [map_compl', n.fine, compl_top]
  trace := by
    -- Each of the sets has fewer than κ elements, so it can be enumerated by ordinals below κ.
    have e (z : Coordinate A H) : ↥z.2.trace ↪ κ.ord.ToType := Classical.choice
      ((z.2.short.trans (r z.1).length_lt.le).trans_eq (mk_ord_toType _).symm)
    refine ⟨_, n, fun b i z ↦ if ∃ w : i ∈ z.2.trace, e z ⟨i, w⟩ = b then ⊤ else ⊥,
      fun b i j d ↦ funext fun z ↦ ?_, fun i z ↦ ?_⟩
    · simp only [Pi.inf_apply, Pi.bot_apply]
      split_ifs with h k
      · obtain ⟨⟨_, a⟩, _, c⟩ := h, k
        exact (d (congrArg Subtype.val ((e z).injective (a.trans c.symm)))).elim
      all_goals simp
    -- If i belongs to the set, then it is the element with the number e z i.
    by_cases h : i ∈ z.2.trace
    · refine le_top.trans (le_trans ?_ ((le_iSup (fun b z ↦
        if ∃ w : i ∈ z.2.trace, e z ⟨i, w⟩ = b then (⊤ : (A z.1).D) else ⊥) (e z ⟨i, h⟩)) z))
      simp [h]
    simp [atTag, h]

/-- The product is as required of a stage, if all its factors are good up to ξ and preserve the
regularity of δ, and if it is not trivial. -/
theorem isStageFor (h : ℵ₀ ≤ #H) (few : #(Coordinate A H) ≤ #H) (r : ∀ y, (A y).IsSmall κ #H)
    (good : ∀ y, Goodness.IsGoodUpTo (A y).D ξ)
    (regular : ∀ y, PreservesRegular (A y).D δ) [Nontrivial (Product A H)] :
    IsStageFor H δ ξ ⟨Product A H, base A H⟩ where
  few := let ⟨T, E, k, e, _⟩ := exists_centering h few r; ⟨T, E, k, e⟩
  good d k r := goodVal_of_components
    (fun z ↦ .of_complete (atCoordinate z) (atCoordinate_surjective z)) (fun _ ↦ funext)
    (r.aleph0_le.trans_lt (lt_succ d)) (lt_succ d) fun z ↦ good z.1 d k r
  regular := .of_components
    (fun z ↦ .of_complete (κ := max ℵ₀ (succ δ)) (atCoordinate z) (atCoordinate_surjective z))
    (fun _ ↦ funext) (le_max_left _ _) ((le_succ _).trans (le_max_right _ _))
    ((lt_succ _).trans_le (le_max_right _ _)) fun z ↦ regular z.1
  nontrivial := inferInstance

end Arm

end TreeProperty
