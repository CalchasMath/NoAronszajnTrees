module

public import NoAronszajn.Statement

/-!
# Vopěnka's principle for families of types

The main theorem starts from a Vopěnka cardinal T: among any T many structures of size less than T,
for one language of size less than T, there are two such that one of them can be elementarily
embedded in the other. What do we want from this? Suppose that for every cardinal t < T some sets
and some operations on them are given. They may be complicated, and they may depend on arbitrary
choices. Then we want two cardinals t < r below T and an elementary embedding j which sends the sets
and operations at t to those at r. Moreover t should be the critical point of j; that is, j fixes
all ordinals below t and sends t to r.

This is usually expressed by elementary embeddings between levels of the cumulative hierarchy, which
respect a given class. In our development the given sets are types, and so we prefer a formulation
which speaks about types directly.

**The idea.** Let base types X_i(t) be given for every cardinal t < T. Over these types and the
ordinals below t we form all types of finite order: with two types we form the type of all functions
from the first to the second, and with a type we form its power set. Let us call the results the
*simple types* at t. The constants are elements c_k(t) of simple types, for instance the operations
of an algebra. What should an elementary embedding from t to r be? It is a family of maps, one for
each simple type, from the type at t to the type at r. We ask that these maps commute with the
application of functions and with membership, and that j(α) = α for all ordinals α < t; this is the
structure `TypeEmbedding`. Moreover we want that j(c_k(t)) = c_k(r) for every constant.

Why is this enough, although no formula occurs in the definition? Whenever we want to know that j
preserves a certain notion, we take this notion as one more constant. If for example the function
which sends a set A to its complement is a constant, then j(Aᶜ) = j(A)ᶜ for all sets A. The reader
should note that a constant may be of any finite order. So quantifiers over subsets and over
functions do no harm.

The theorem which we need is `exists_typeEmbedding`. For its proof we use the principle for T many
structures, one for each α < T. The domain of the α-th structure consists of the ordinals below some
η > α, and of all elements of all simple types at all cardinals below η. It has α as a distinguished
element. So a map e between two of these structures moves some ordinal. Let δ be the least ordinal
which is moved. A structure has relations from which we can read off that δ is an inaccessible
cardinal t and that e(δ) is an inaccessible cardinal r. Then e sends the simple types at t to those
at r, and this is the embedding which we want.

Only one point needs an argument. We want t and r to be closed under a given function F. Suppose
that x < δ, but F(x) ≥ δ. Since x is fixed by e, so is F(x), and hence e has a fixed point above δ.
This is impossible, by an argument of Kunen. For then the supremum λ of the sequence δ, e(δ),
e(e(δ)), … exists in the domain. If the structure knows a cofinal ω-sequence in λ, then this
sequence is fixed by e, and so are all its members. But e moves every ordinal between δ and λ.

## Main definitions

* `Vopenka.path`: a cofinal function on the cofinality of an ordinal.
* `SimpleType`, `SimpleType.El`: the simple types over given base types, and their elements at a
  cardinal t.
* `TypeEmbedding`: a family of maps between the simple types at t and those at r.
* `Family`: base types and constants for all cardinals with a certain property.
* `HoldsAtClosurePoints`: all inaccessible cardinals below T which are closed under some function
  have a certain property.

## Main results

* `Vopenka.RespectsOrdinals.exists_critical`: the least ordinal which is moved by a map as above is
  regular and closed under F, and so is its image.
* `exists_typeEmbedding`: Vopěnka's principle for families of types.
* `HoldsAtClosurePoints.exists_cardinal`: if T is a Vopěnka cardinal, then some cardinal has such a
  property.
-/

@[expose] public section

open Cardinal Order Set FirstOrder NoAronszajn
open scoped Classical
universe u
noncomputable section

namespace TreeProperty

/-- The ordering of `o.ToType` is the ordering of the corresponding ordinals. -/
theorem toOrd_lt {o : Ordinal.{u}} {x y : o.ToType} : x.toOrd.val < y.toOrd.val ↔ x < y :=
  Ordinal.ToType.mk.symm.lt_iff_lt

/-! ### The least ordinal which is moved

In this section e is an increasing function on the ordinals below η. It commutes with a function F,
with the cofinality function, and with a fixed choice of cofinal functions, one for each ordinal.
-/

namespace Vopenka

/-- Every ordinal x has a cofinal function on its cofinality. -/
theorem exists_path (x : Ordinal.{u}) : ∃ p : Ordinal.{u} → Ordinal.{u},
    (∀ i < x.cof.ord, p i < x) ∧ ∀ y < x, ∃ i < x.cof.ord, y ≤ p i := by
  obtain ⟨D, m, k⟩ := Order.exists_cof_eq x.ToType
  rw [Ordinal.cof_toType] at k
  obtain ⟨e⟩ := Cardinal.eq.mp (k.trans (mk_ord_toType x.cof).symm)
  let p (i : Ordinal.{u}) := if h : i < x.cof.ord then (e.symm (.mk ⟨i, h⟩)).val.toOrd.val else 0
  have eq (i) (h : i < x.cof.ord) : p i = (e.symm (.mk ⟨i, h⟩)).val.toOrd.val := dite_eq_left h
  refine ⟨p, fun i h ↦ (eq i h).trans_lt (e.symm _).val.toOrd.property, fun y hy ↦ ?_⟩
  obtain ⟨c, l, w⟩ := m (.mk ⟨y, hy⟩)
  refine ⟨_, (e ⟨c, l⟩).toOrd.property, ?_⟩
  rw [eq _ (e ⟨c, l⟩).toOrd.property, Subtype.coe_eta, OrderIso.apply_symm_apply,
    Equiv.symm_apply_apply]
  exact (OrderIso.le_symm_apply _).mpr w

/-- A cofinal function on the cofinality of x. -/
def path (x : Ordinal.{u}) : Ordinal.{u} → Ordinal.{u} := (exists_path x).choose

variable {x i y : Ordinal.{u}}

/-- Its values are less than x. -/
theorem path_lt (h : i < x.cof.ord) : path x i < x := (exists_path x).choose_spec.1 i h

/-- They are cofinal in x. -/
theorem exists_le_path (h : y < x) : ∃ i < x.cof.ord, y ≤ path x i :=
  (exists_path x).choose_spec.2 y h

/-- The function e is increasing on the ordinals below η, it fixes the ordinals below b, it commutes
with F, with the cofinality and with the cofinal functions, and it sends ordinals which are closed
under F to such ordinals. -/
structure RespectsOrdinals (F : Ordinal.{u} → Ordinal.{u}) (η b : Ordinal.{u})
    (e : Ordinal.{u} → Ordinal.{u}) : Prop where
  mono : ∀ ⦃x y⦄, x < y → y < η → e x < e y
  fixed : ∀ x < b, e x = x
  map : ∀ x < η, F x < η → e (F x) = F (e x)
  cof : ∀ x < η, e x.cof.ord = (e x).cof.ord
  path : ∀ x < η, ∀ i < x.cof.ord, e (path x i) = path (e x) (e i)
  closed : ∀ x < η, (∀ y < x, F y < x) → ∀ y < e x, F y < e x

/-- Let e be such a function, let e α ≠ α, and let F x < η for all x ≤ α. Then the least ordinal δ
which is moved by e is moved upwards, and both δ and e δ are regular and closed under F. -/
theorem RespectsOrdinals.exists_critical {F e : Ordinal.{u} → Ordinal.{u}} {η b α : Ordinal.{u}}
    (h : RespectsOrdinals F η b e) (hb : Ordinal.omega0 < b) (hα : α < η) (room : ∀ x ≤ α, F x < η)
    (moved : e α ≠ α) : ∃ δ < η, b ≤ δ ∧ δ < e δ ∧ (∀ x < δ, e x = x) ∧ (∀ x < δ, F x < δ) ∧
      (∀ x < e δ, F x < e δ) ∧ δ.cof.ord = δ ∧ (e δ).cof.ord = e δ := by
  -- An increasing function on the ordinals never goes down.
  have up (x) (hx : x < η) : x ≤ e x := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_contra! l
      exact (ih _ l (l.trans hx)).not_gt (h.mono l hx)
  obtain ⟨δ, ⟨ne, le⟩, least⟩ := wellFounded_lt.has_min {x | e x ≠ x ∧ x ≤ α} ⟨α, moved, le_rfl⟩
  have δη := le.trans_lt hα
  have fixed (x) (l : x < δ) : e x = x := by
    by_contra n
    exact least x ⟨n, l.le.trans le⟩ l
  have big : δ < e δ := (up δ δη).lt_of_ne ne.symm
  have bδ : b ≤ δ := not_lt.mp fun l ↦ ne (h.fixed _ l)
  -- Claim. δ is closed under F. Suppose that x < δ and F x ≥ δ. Then F x is fixed by e.
  have cl (x) (hx : x < δ) : F x < δ := by
    by_contra! over
    have ρη := room x (hx.le.trans le)
    have ρ : e (F x) = F x := (h.map x (hx.trans δη) ρη).trans (congrArg F (fixed x hx))
    -- The sequence δ, e δ, e (e δ), … increases and stays below F x.
    let v (n : ℕ) := e^[n] δ
    have vs (n) : v (n + 1) = e (v n) := Function.iterate_succ_apply' e n δ
    have low (n) : v n < F x := by
      induction n with
      | zero => exact over.lt_of_ne fun h ↦ ne (by rw [h, ρ])
      | succ n ih => rw [vs]; exact (h.mono ih ρη).trans_eq ρ
    have step : StrictMono v := strictMono_nat_of_lt_succ fun n ↦ by
      induction n with
      | zero => rw [vs]; exact big
      | succ n ih => rw [vs n, vs (n + 1)]; exact h.mono ih ((low _).trans ρη)
    -- Let l be its supremum. It has cofinality ω, and e sends points below l to points below l.
    let l := ⨆ n, v n
    have lη : l < η := (Ordinal.iSup_le fun n ↦ (low n).le).trans_lt ρη
    have lt (n) : v n < l := (step n.lt_succ_self).trans_le (Ordinal.le_iSup v _)
    have cof : l.cof.ord = Ordinal.omega0 := by
      rw [show l.cof = ℵ₀ by simpa using Ordinal.lift_cof_iSup step, ord_aleph0]
    have stays (y) (hy : y < l) : e y < l := by
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hy
      exact ((h.mono hn ((low n).trans ρη)).trans_eq (vs n).symm).trans (lt _)
    have nat (n : Ordinal.{u}) (hn : n < l.cof.ord) : e n = n :=
      fixed _ (((hn.trans_eq cof).trans hb).trans_le bδ)
    have cof' : (e l).cof.ord = l.cof.ord := by
      rw [← h.cof l lη, cof]
      exact fixed _ (hb.trans_le bδ)
    -- So e l = l, since a cofinal sequence in e l consists of images of points below l.
    have eq : e l = l := (up l lη).eq_of_not_lt' fun lt' ↦ by
      obtain ⟨n, hn, k⟩ := exists_le_path lt'
      rw [cof'] at hn
      have := h.path l lη n hn
      rw [nat n hn] at this
      exact (stays _ (path_lt hn)).not_ge (k.trans_eq this.symm)
    -- Hence the cofinal sequence in l is fixed. But e moves every point between δ and l.
    obtain ⟨n, hn, k⟩ := exists_le_path (lt 0)
    have fix : e (Vopenka.path l n) = Vopenka.path l n := by rw [h.path l lη n hn, eq, nat n hn]
    have ex := Ordinal.lt_iSup_iff.mp (path_lt hn)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex)
      fun z ↦ (z ▸ Nat.find_spec ex).not_ge k
    have a : v m ≤ Vopenka.path l n := not_lt.mp (Nat.find_min ex (hm ▸ m.lt_succ_self))
    have b : Vopenka.path l n < v (m + 1) := by simpa only [hm] using Nat.find_spec ex
    refine b.not_ge ?_
    rw [vs, ← fix]
    exact a.eq_or_lt.elim (fun h ↦ (congrArg e h).le)
      fun l' ↦ (h.mono l' ((path_lt hn).trans lη)).le
  -- δ is regular. Otherwise e δ would have the same cofinal function.
  have reg : δ.cof.ord = δ := (Ordinal.ord_cof_le δ).eq_of_not_lt fun lt ↦ by
    have c : (e δ).cof.ord = δ.cof.ord := (h.cof δ δη).symm.trans (fixed _ lt)
    obtain ⟨i, hi, k⟩ := exists_le_path big
    rw [c] at hi
    have := h.path δ δη i hi
    rw [fixed _ (hi.trans lt), fixed _ (path_lt hi)] at this
    exact (path_lt hi).not_ge (k.trans_eq this.symm)
  exact ⟨δ, δη, bδ, big, fixed, cl, h.closed δ δη cl, reg,
    (h.cof δ δη).symm.trans (congrArg e reg)⟩

/-! ### Structures with ternary relations

For our purposes it suffices to consider structures with ternary relations and nothing else, and we
only use that the map in Vopěnka's principle respects these relations.
-/

/-- The language with a set Λ of ternary relation symbols and nothing else. -/
def ternary (Λ : Type u) : Language.{u, u} := ⟨fun _ ↦ PEmpty, fun n ↦ {_l : Λ // n = 3}⟩

/-- Let T be a Vopěnka cardinal, and let T many sets of size less than T be given, each of them with
ternary relations R l for l in a set Λ of size less than T. Then there is a map between two of these
sets which respects all relations. -/
theorem exists_map {T : Cardinal.{u}} (v : IsVopenka T) {Λ I : Type u} (hΛ : #Λ < T) (hI : #I = T)
    (S : I → Type u) (hS : ∀ i, #(S i) < T) (R : ∀ i, Λ → S i → S i → S i → Prop) :
    ∃ i j, i ≠ j ∧ ∃ e : S i → S j, ∀ l p q r, R j l (e p) (e q) (e r) ↔ R i l p q r := by
  let _ (i) : (ternary Λ).Structure (S i) := ⟨fun f ↦ f.elim, fun l x ↦
    R i l.val (x (l.property ▸ 0)) (x (l.property ▸ 1)) (x (l.property ▸ 2))⟩
  have few : (ternary Λ).card < T := by
    refine (mk_le_of_injective (β := Λ) (f := Sum.elim (fun f ↦ f.2.elim) fun l ↦ l.2.val)
      ?_).trans_lt hΛ
    rintro (⟨_, ⟨⟩⟩ | ⟨_, l, rfl⟩) (⟨_, ⟨⟩⟩ | ⟨_, k, rfl⟩) h
    obtain rfl : l = k := h
    rfl
  obtain ⟨i, j, ne, ⟨e⟩⟩ := v.2 (ternary Λ) I S few hI hS
  exact ⟨i, j, ne, e, fun l p q r ↦ e.map_rel (n := 3) ⟨l, rfl⟩ ![p, q, r]⟩

end Vopenka

/-! ### Simple types

The simple types are formal expressions, and `El` assigns a set to such an expression.
-/

/-- The simple types over base types with names in ι: the base types, the type of the ordinals below
the given cardinal, power sets and function spaces. -/
inductive SimpleType (ι : Type u) : Type u
  | base (i : ι)
  | ordinal
  | set (σ : SimpleType ι)
  | fn (σ τ : SimpleType ι)

namespace SimpleType
variable {ι : Type u} {T t : Cardinal.{u}} {X : ι → Type u}

/-- The elements of a simple type at the cardinal t, for the base types X i. -/
@[reducible] def El (t : Cardinal.{u}) (X : ι → Type u) : SimpleType ι → Type u
  | .base i => X i
  | .ordinal => t.ord.ToType
  | .set σ => Set (σ.El t X)
  | .fn σ τ => σ.El t X → τ.El t X

/-- If T is inaccessible, and if t and all base types are smaller than T, then so are all simple
types. -/
theorem mk_el_lt (big : T.IsInaccessible) (h : t < T) (small : ∀ i, #(X i) < T) :
    ∀ σ : SimpleType ι, #(σ.El t X) < T
  | .base i => small i
  | .ordinal => (mk_ord_toType t).trans_lt h
  | .set σ => (mk_set (α := σ.El t X)).trans_lt
      (big.isStrongLimit.isStrongPrelimit (mk_el_lt big h small σ))
  | .fn σ τ => by
    refine ((mk_arrow _ _).trans_le ?_).trans_lt (big.isStrongLimit.isStrongPrelimit
      (mul_lt_of_lt big.aleph0_lt.le (mk_el_lt big h small τ) (mk_el_lt big h small σ)))
    rw [lift_id, lift_id, power_mul]
    exact power_le_power_right (cantor _).le

/-- A simple type as a word, in Polish notation. -/
def word : SimpleType ι → List (Option (Option (Option ι)))
  | .base i => [some (some (some i))]
  | .ordinal => [none]
  | .set σ => some none :: σ.word
  | .fn σ τ => some (some none) :: (σ.word ++ τ.word)

/-- Words can be read in only one way. -/
theorem word_append (σ : SimpleType ι) :
    ∀ (τ : SimpleType ι) (l m), σ.word ++ l = τ.word ++ m → σ = τ ∧ l = m := by
  induction σ with
  | base i => rintro (_ | _ | _ | _) l m h <;> simp_all [word]
  | ordinal => rintro (_ | _ | _ | _) l m h <;> simp_all [word]
  | set σ ih =>
    rintro (_ | _ | τ | _) l m h <;> simp [word] at h
    simpa using ih _ _ _ h
  | fn σ σ' ih ih' =>
    rintro (_ | _ | _ | ⟨τ, τ'⟩) l m h <;> simp [word] at h
    obtain ⟨rfl, k⟩ := ih _ _ _ h
    simpa using ih' _ _ _ k

/-- If T is uncountable and there are fewer than T base types, then there are fewer than T simple
types. -/
theorem mk_lt (big : ℵ₀ < T) (small : #ι < T) : #(SimpleType ι) < T := by
  refine (mk_le_of_injective (f := word)
    fun σ τ h ↦ (word_append σ τ [] [] (by rw [h])).1).trans_lt ?_
  rw [mk_list_eq_max, mk_option, mk_option, mk_option]
  have one := one_lt_aleph0.trans big
  exact max_lt big (add_lt_of_lt big.le (add_lt_of_lt big.le (add_lt_of_lt big.le small one) one)
    one)

end SimpleType

/-! ### Embeddings

An embedding commutes with application and membership. So it commutes with every function which is
sent to the corresponding function, and by induction we could show the same for every formula.
-/

/-- An embedding of the simple types over X at the cardinal t in the simple types over Y at r. -/
structure TypeEmbedding {ι : Type u} (t r : Cardinal.{u}) (X Y : ι → Type u) where
  /-- The map from σ at t to σ at r. -/
  map : ∀ {σ : SimpleType ι}, σ.El t X → σ.El r Y
  map_app : ∀ {σ τ : SimpleType ι} (f : σ.El t X → τ.El t X) (a : σ.El t X),
    map (f a) = (map (σ := .fn σ τ) f : σ.El r Y → τ.El r Y) (map a)
  map_mem : ∀ {σ : SimpleType ι} (A : Set (σ.El t X)) (a : σ.El t X),
    let B : Set (σ.El r Y) := map (σ := .set σ) A
    map a ∈ B ↔ a ∈ A
  map_ordinal : ∀ a : t.ord.ToType,
    (map (σ := .ordinal) a : r.ord.ToType).toOrd.val = a.toOrd.val

namespace TypeEmbedding
variable {ι : Type u} {t r : Cardinal.{u}} {X Y : ι → Type u} (j : TypeEmbedding t r X Y)
    {σ τ ρ : SimpleType ι}

/-- If j sends the function c to c', then it sends c a to c' (j a). -/
theorem map_one {c : σ.El t X → τ.El t X} {c' : σ.El r Y → τ.El r Y}
    (h : j.map (σ := .fn σ τ) c = c') (a : σ.El t X) : j.map (c a) = c' (j.map a) :=
  (j.map_app c a).trans (congrFun h _)

/-- The same for functions of two variables. -/
theorem map_two {c : σ.El t X → τ.El t X → ρ.El t X} {c' : σ.El r Y → τ.El r Y → ρ.El r Y}
    (h : j.map (σ := .fn σ (.fn τ ρ)) c = c') (a : σ.El t X) (b : τ.El t X) :
    j.map (c a b) = c' (j.map a) (j.map b) :=
  j.map_one (j.map_one h a) b

/-- The maps are injective. -/
theorem injective : Function.Injective (j.map (σ := σ)) := fun a b e ↦
  (mem_singleton_iff.mp ((j.map_mem {a} b).mp (e ▸ (j.map_mem {a} a).mpr rfl))).symm

/-- For ordinals α < t the ordinals below j(α) are the images of the ordinals below α. -/
theorem lt_map_ordinal {α : t.ord.ToType} {y : r.ord.ToType} :
    y < j.map (σ := .ordinal) α ↔ ∃ β < α, j.map (σ := .ordinal) β = y := by
  refine ⟨fun h ↦ ?_, fun ⟨β, h, e⟩ ↦ ?_⟩
  · rw [← toOrd_lt, j.map_ordinal] at h
    exact ⟨.mk ⟨_, h.trans α.toOrd.property⟩, toOrd_lt.mp (by simpa using h),
      Ordinal.ToType.mk.symm.injective (Subtype.ext ((j.map_ordinal _).trans (by simp)))⟩
  rw [← e, ← toOrd_lt, j.map_ordinal, j.map_ordinal]
  exact toOrd_lt.mpr h

/-- A set with fewer than t elements can be enumerated by the ordinals below some α < t. -/
theorem exists_enumeration {I : Type u} (few : #I < t) :
    ∃ (α : t.ord.ToType) (i : Iio α → I), Function.Surjective i := by
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #I)
  have l (β : Iio (Ordinal.ToType.mk (o := t.ord) ⟨(#I).ord, ord_lt_ord.mpr few⟩)) :
      β.val.toOrd.val < (#I).ord := by simpa using toOrd_lt.mpr β.property
  refine ⟨_, fun β ↦ e (.mk ⟨_, l β⟩), fun x ↦ ?_⟩
  have k := (e.symm x).toOrd.property
  exact ⟨⟨.mk ⟨_, k.trans (ord_lt_ord.mpr few)⟩, Ordinal.ToType.mk.lt_iff_lt.mpr k⟩, by simp⟩

end TypeEmbedding

/-! ### The structures

The domain of the structure with the number α consists of the ordinals below η, and of the triples
(y,σ,a), where y < η is an ordinal such that base types are given for the cardinal |y|, σ is a
simple type, and a is an element of σ at |y|. There are two kinds of relations. Those which belong
to an `OrdinalSymbol` speak only about ordinals and give us the hypotheses of `RespectsOrdinals`.
The others connect the triples with each other and with the ordinals.
-/

/-- Base types and constants for all cardinals t with the property E. -/
structure Family (E : Cardinal.{u} → Prop) where
  /-- The names of the base types. -/
  ι : Type u
  X : ∀ t, E t → ι → Type u
  /-- The names of the constants. -/
  K : Type u
  type : K → SimpleType ι
  val : ∀ t (h : E t) k, (type k).El t (X t h)

namespace Vopenka

/-- The symbols for relations between ordinals. -/
inductive OrdinalSymbol (b : Ordinal.{u}) : Type u
  | any | less | next | cof | path | closed | point
  | fixed (a : b.ToType)

/-- The relations between ordinals, for a function F and the distinguished ordinal α. -/
def OrdinalSymbol.Holds {b : Ordinal.{u}} (F : Ordinal.{u} → Ordinal.{u}) (α : Ordinal.{u}) :
    OrdinalSymbol b → Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Prop
  | .any, _, _, _ => True
  | .less, x, y, _ => x < y
  | .next, x, y, _ => y = F x
  | .cof, x, y, _ => y = x.cof.ord
  | .path, x, y, z => y < x.cof.ord ∧ z = Vopenka.path x y
  | .closed, x, _, _ => ∀ y < x, F y < x
  | .point, x, _, _ => x = α
  | .fixed a, x, _, _ => x = a.toOrd.val

/-- The symbols for relations between elements of simple types. -/
inductive TypeSymbol (ι K : Type u) : Type u
  | fibre (σ : SimpleType ι)
  | position
  | app (σ τ : SimpleType ι)
  | mem (σ : SimpleType ι)
  | value (k : K)

variable {E : Cardinal.{u} → Prop} (M : Family E) {η ζ b α β : Ordinal.{u}}
  {F : Ordinal.{u} → Ordinal.{u}} {T : Cardinal.{u}}

/-- The ordinals y below η for which |y| has the property E. -/
abbrev Places (E : Cardinal.{u} → Prop) (η : Ordinal.{u}) : Type u :=
  {y : η.ToType // E y.toOrd.val.card}

/-- The domain of the structures. -/
abbrev Domain (η : Ordinal.{u}) : Type u := η.ToType ⊕
  Σ (y : Places E η) (σ : SimpleType M.ι), σ.El y.val.toOrd.val.card (M.X _ y.property)

variable {M}

/-- The relations of the structures. A triple (y,σ,a) is connected with the ordinal y by `fibre`,
and the triple (y,`ordinal`,a) is connected with the ordinal a by `position`. The symbols `app` and
`mem` stand for application and membership, and `value` for the constants. -/
def Holds (F : Ordinal.{u} → Ordinal.{u}) (b α η : Ordinal.{u}) :
    OrdinalSymbol b ⊕ TypeSymbol M.ι M.K → Domain M η → Domain M η → Domain M η → Prop
  | .inl s, p, q, r => ∃ x y z, p = .inl x ∧ q = .inl y ∧ r = .inl z ∧
      s.Holds F α x.toOrd y.toOrd z.toOrd
  | .inr (.fibre σ), p, q, _ => ∃ y a, p = .inr ⟨y, σ, a⟩ ∧ q = .inl y.val
  | .inr .position, p, q, _ => ∃ y, ∃ a : (Cardinal.ord _).ToType, ∃ x,
      p = .inr ⟨y, .ordinal, a⟩ ∧ q = .inl x ∧ a.toOrd.val = x.toOrd.val
  | .inr (.app σ τ), p, q, r => ∃ y, ∃ f : σ.El _ _ → τ.El _ _, ∃ a,
      p = .inr ⟨y, .fn σ τ, f⟩ ∧ q = .inr ⟨y, σ, a⟩ ∧ r = .inr ⟨y, τ, f a⟩
  | .inr (.mem σ), p, q, _ => ∃ y, ∃ A : Set (σ.El _ _), ∃ a,
      p = .inr ⟨y, .set σ, A⟩ ∧ q = .inr ⟨y, σ, a⟩ ∧ a ∈ A
  | .inr (.value k), p, _, _ => ∃ y, p = .inr ⟨y, M.type k, M.val _ y.property k⟩

/-- The triples with given y and σ are determined by a. -/
theorem fiber_injective {y : Places E η} {σ : SimpleType M.ι} {a a' : σ.El _ (M.X _ y.property)}
    (h : (.inr ⟨y, σ, a⟩ : Domain M η) = .inr ⟨y, σ, a'⟩) : a = a' := by
  cases h
  rfl

/-- Let T be uncountable, and let the elements of a set be named injectively by a natural number and
at most one element of Λ, where Λ has fewer than T elements. Then the set has fewer than T elements.
-/
theorem mk_lt_of_name {S Λ : Type u} (big : ℵ₀ < T) (small : #Λ < T)
    (f : S → ULift.{u} ℕ × Option Λ) (inj : Function.Injective f) : #S < T := by
  refine (mk_le_of_injective inj).trans_lt ?_
  rw [mk_prod, lift_id, lift_id, mk_option]
  exact mul_lt_of_lt big.le (by simpa using big)
    (add_lt_of_lt big.le small (one_lt_aleph0.trans big))

/-- If T is inaccessible and b < T, and if there are fewer than T base types and constants, then
there are fewer than T symbols. -/
theorem mk_symbols_lt (big : T.IsInaccessible) (hb : b < T.ord) (hι : #M.ι < T) (hK : #M.K < T) :
    #(OrdinalSymbol b ⊕ TypeSymbol M.ι M.K) < T := by
  have inf := big.aleph0_lt
  have few : #(b.ToType ⊕ (SimpleType M.ι × SimpleType M.ι) ⊕ M.K) < T := by
    have c := SimpleType.mk_lt inf hι
    simp only [mk_sum, mk_prod, lift_id, mk_toType]
    exact add_lt_of_lt inf.le (lt_ord.mp hb) (add_lt_of_lt inf.le (mul_lt_of_lt inf.le c c) hK)
  refine mk_lt_of_name inf few (fun
    | .inl .any => (⟨0⟩, none)
    | .inl .less => (⟨1⟩, none)
    | .inl .next => (⟨2⟩, none)
    | .inl .cof => (⟨3⟩, none)
    | .inl .path => (⟨4⟩, none)
    | .inl .closed => (⟨5⟩, none)
    | .inl .point => (⟨6⟩, none)
    | .inl (.fixed a) => (⟨7⟩, some (.inl a))
    | .inr (.fibre σ) => (⟨8⟩, some (.inr (.inl (σ, σ))))
    | .inr .position => (⟨9⟩, none)
    | .inr (.app σ τ) => (⟨10⟩, some (.inr (.inl (σ, τ))))
    | .inr (.mem σ) => (⟨11⟩, some (.inr (.inl (σ, σ))))
    | .inr (.value k) => (⟨12⟩, some (.inr (.inr k)))) ?_
  rintro ((_ | _ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _))
    ((_ | _ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _)) h <;> simp_all

/-- If T is inaccessible and η < T, and if there are fewer than T base types, all of them smaller
than T, then the domains have fewer than T elements. -/
theorem mk_domain_lt (big : T.IsInaccessible) (hη : η < T.ord) (hι : #M.ι < T)
    (small : ∀ t h i, t < T → #(M.X t h i) < T) : #(Domain M η) < T := by
  have few : #η.ToType < T := by rw [mk_toType]; exact lt_ord.mp hη
  rw [mk_sum, lift_id, lift_id, mk_sigma]
  refine add_lt_of_lt big.aleph0_lt.le few
    (sum_lt_of_isRegular big.isRegular ((mk_subtype_le _).trans_lt few) fun y ↦ ?_)
  have lt : y.val.toOrd.val.card < T := lt_ord.mp (y.val.toOrd.property.trans hη)
  rw [mk_sigma]
  exact sum_lt_of_isRegular big.isRegular (SimpleType.mk_lt big.aleph0_lt hι)
    fun σ ↦ σ.mk_el_lt big lt fun i ↦ small _ _ i lt

/-! ### From a map between two structures to an embedding

Now we put this together. The least ordinal which is moved by a map between two structures is an
inaccessible cardinal t, and so is its image r. The elements of the simple types at t are sent to
elements of the simple types at r, and the relations of the structures tell us that these maps
commute with application, with membership and with the constants.
-/

/-- Let e be a map which respects all relations, from a structure with the distinguished ordinal α
to a structure with another distinguished ordinal β. Let F x ≥ 2^|x| for all x, and suppose that all
inaccessible cardinals t < T which are at least b and closed under F have the property E. Then there
are such cardinals t < r and an embedding from t to r which respects the constants. -/
theorem exists_typeEmbedding (e : Domain M η → Domain M ζ) (hb : b ≤ η) (inf : Ordinal.omega0 < b)
    (αη : α < η) (room : ∀ x ≤ α, F x < η) (ne : α ≠ β)
    (strong : ∀ x : Ordinal.{u}, ((2 : Cardinal.{u}) ^ x.card).ord ≤ F x)
    (hE : ∀ t : Cardinal.{u}, b ≤ t.ord → t.ord < T.ord → t.IsInaccessible →
      (∀ x < t.ord, F x < t.ord) → E t) (hη : η ≤ T.ord) (hζ : ζ ≤ T.ord)
    (h : ∀ l p q r, Holds F b β ζ l (e p) (e q) (e r) ↔ Holds F b α η l p q r) :
    ∃ (t r : Cardinal.{u}) (ht : E t) (hr : E r), b ≤ t.ord ∧ t < r ∧ r.ord < ζ ∧
      t.IsInaccessible ∧ (∀ x < r.ord, F x < r.ord) ∧
      ∃ j : TypeEmbedding t r (M.X t ht) (M.X r hr), ∀ k, j.map (M.val t ht k) = M.val r hr k := by
  -- The map e sends ordinals to ordinals. We regard it as a function e' on the ordinals below η.
  have im (x : η.ToType) : ∃ y : ζ.ToType, e (.inl x) = .inl y :=
    have ⟨y, _, _, hy, _⟩ :=
      (h (.inl .any) (.inl x) (.inl x) (.inl x)).mpr ⟨x, x, x, rfl, rfl, rfl, trivial⟩
    ⟨y, hy⟩
  choose o ho using im
  let i (x : Ordinal.{u}) (hx : x < η) : η.ToType := .mk ⟨x, hx⟩
  have hi (x hx) : (i x hx).toOrd.val = x := by simp [i]
  let e' (x : Ordinal.{u}) : Ordinal.{u} := if hx : x < η then (o (i x hx)).toOrd else 0
  have he (x hx) : (o (i x hx)).toOrd.val = e' x :=
    (dite_eq_left (t := fun hx ↦ (o (i x hx)).toOrd.val) hx).symm
  have rel (s : OrdinalSymbol b) {x y z} (hx : x < η) (hy : y < η) (hz : z < η) :
      s.Holds F β (e' x) (e' y) (e' z) ↔ s.Holds F α x y z := by
    simpa [Holds, ho, he, hi] using h (.inl s) (.inl (i x hx)) (.inl (i y hy)) (.inl (i z hz))
  have res : RespectsOrdinals F η b e' := {
    mono _ _ l hy := (rel .less (l.trans hy) hy hy).mpr l
    fixed x hx := by
      have l := hx.trans_le hb
      simpa [OrdinalSymbol.Holds] using
        (rel (.fixed (.mk ⟨x, hx⟩)) l l l).mpr (by simp [OrdinalSymbol.Holds])
    map x hx hy := (rel .next hx hy hy).mpr rfl
    cof x hx := (rel .cof hx ((Ordinal.ord_cof_le x).trans_lt hx) hx).mpr rfl
    path x hx a ha := ((rel .path hx (ha.trans_le ((Ordinal.ord_cof_le x).trans hx.le))
      ((path_lt ha).trans hx)).mpr ⟨ha, rfl⟩).2
    closed x hx cl := (rel .closed hx hx hx).mpr cl }
  have moved : e' α = β := (rel .point αη αη αη).mpr rfl
  obtain ⟨δ, δη, bδ, lt, fixed, cl, cl', reg, reg'⟩ :=
    res.exists_critical inf αη room (moved.trans_ne ne.symm)
  -- So the least ordinal δ which is moved, and its image, are inaccessible cardinals t and r.
  have card {x : Ordinal.{u}} (reg : x.cof.ord = x) : x.card.ord = x := by
    rw [show x.card = x.cof by simpa using (congrArg Ordinal.card reg).symm, reg]
  have good {x : Ordinal.{u}} (big : b ≤ x) (reg : x.cof.ord = x) (cl : ∀ y < x, F y < x) :
      x.card.IsInaccessible := by
    refine ⟨ord_lt_ord.mp ?_, ?_, fun c hc ↦ ord_lt_ord.mp ?_⟩
    · rw [ord_aleph0, card reg]
      exact inf.trans_le big
    · rw [card reg, ← ord_le_ord, card reg, reg]
    rw [card reg]
    refine lt_of_le_of_lt ?_ (cl c.ord ((ord_lt_ord.mpr hc).trans_eq (card reg)))
    simpa using strong c.ord
  obtain ⟨y, rfl⟩ : ∃ y : η.ToType, y.toOrd.val = δ := ⟨i δ δη, hi _ _⟩
  have hy : e' y.toOrd.val = (o y).toOrd.val := by rw [← he _ δη]; simp [i]
  rw [hy] at lt cl' reg'
  have b' := bδ.trans lt.le
  have ht := hE _ (bδ.trans_eq (card reg).symm) ((card reg).trans_lt (δη.trans_le hη))
    (good bδ reg cl) (by rwa [card reg])
  have hr := hE _ (b'.trans_eq (card reg').symm)
    ((card reg').trans_lt ((o y).toOrd.property.trans_le hζ)) (good b' reg' cl')
    (by rwa [card reg'])
  -- The map e sends the triples at t to triples at r with the same simple type.
  let p : Places E η := ⟨y, ht⟩
  let q : Places E ζ := ⟨o y, hr⟩
  have fib (σ : SimpleType M.ι) (a : σ.El _ (M.X _ ht)) :
      ∃ a' : σ.El _ (M.X _ hr), e (.inr ⟨p, σ, a⟩) = .inr ⟨q, σ, a'⟩ := by
    obtain ⟨y', a', e₁, e₂⟩ :=
      (h (.inr (.fibre σ)) (.inr ⟨p, σ, a⟩) (.inl y) (.inl y)).mpr ⟨p, a, rfl, rfl⟩
    rw [ho] at e₂
    obtain rfl : y' = q := Subtype.ext (Sum.inl.inj e₂).symm
    exact ⟨a', e₁⟩
  choose j hj using fib
  -- The remaining relations show that this is an embedding which respects the constants.
  refine ⟨_, _, ht, hr, bδ.trans_eq (card reg).symm, ?_, ?_, good bδ reg cl,
    by rwa [card reg'], ⟨fun {σ} ↦ j σ, ?_, ?_, ?_⟩, ?_⟩
  · rw [← ord_lt_ord, card reg, card reg']
    exact lt
  · rw [card reg']
    exact (o y).toOrd.property
  · intro σ τ f a
    obtain ⟨_, _, _, e₁, e₂, e₃⟩ := (h (.inr (.app σ τ)) (.inr ⟨p, .fn σ τ, f⟩) (.inr ⟨p, σ, a⟩)
      (.inr ⟨p, τ, f a⟩)).mpr ⟨p, f, a, rfl, rfl, rfl⟩
    rw [hj (.fn σ τ) f] at e₁
    rw [hj σ a] at e₂
    rw [hj τ (f a)] at e₃
    cases e₁
    cases e₂
    exact fiber_injective e₃
  · intro σ A a
    have mem {η α : Ordinal.{u}} (y : Places E η) (A : Set (σ.El _ _)) (a r) :
        Holds (M := M) F b α η (.inr (.mem σ)) (.inr ⟨y, .set σ, A⟩) (.inr ⟨y, σ, a⟩) r ↔ a ∈ A :=
      ⟨fun ⟨_, _, _, e₁, e₂, m⟩ ↦ by cases e₁; cases e₂; exact m, fun m ↦ ⟨_, _, _, rfl, rfl, m⟩⟩
    have := h (.inr (.mem σ)) (.inr ⟨p, .set σ, A⟩) (.inr ⟨p, σ, a⟩) (.inl y)
    rw [hj (.set σ) A, hj σ a] at this
    exact (mem _ _ _ _).symm.trans (this.trans (mem _ _ _ _))
  · intro a
    have l := a.toOrd.property.trans_eq (card reg)
    obtain ⟨_, _, _, e₁, e₂, eq⟩ := (h (.inr .position) (.inr ⟨p, .ordinal, a⟩)
      (.inl (i _ (l.trans δη))) (.inl y)).mpr ⟨p, a, _, rfl, rfl, (hi _ _).symm⟩
    rw [hj .ordinal a] at e₁
    rw [ho] at e₂
    cases e₁
    cases e₂
    rw [eq, he, fixed _ l]
  intro k
  obtain ⟨_, e₁⟩ :=
    (h (.inr (.value k)) (.inr ⟨p, _, M.val _ ht k⟩) (.inl y) (.inl y)).mpr ⟨p, rfl⟩
  rw [hj] at e₁
  obtain rfl := congrArg Sigma.fst (Sum.inr.inj e₁)
  exact fiber_injective e₁

end Vopenka

/-! ### The principle

It remains to choose T many structures with fewer than T elements. In each of them we distinguish an
ordinal α < T, and different structures have different distinguished ordinals. So a map between two
of them cannot be the identity on the ordinals.
-/

/-- Vopěnka's principle for families of types. Let T be a Vopěnka cardinal, and let F be a function
which sends cardinals below T to cardinals below T. Let E be a property which every inaccessible
cardinal t between b and T has, if t is closed under F. Let base types and constants be given for
all cardinals with this property, with fewer than T names, where the base types at t < T are smaller
than T. Then there are cardinals t < r between b and T with the property E and an embedding of the
simple types at t in those at r which respects the constants. Moreover t is inaccessible, and r is
closed under F. -/
theorem exists_typeEmbedding {T : Cardinal.{u}} (v : IsVopenka T) {E : Cardinal.{u} → Prop}
    (M : Family E) (hι : #M.ι < T) (hK : #M.K < T) (small : ∀ t h i, t < T → #(M.X t h i) < T)
    {F : Cardinal.{u} → Cardinal.{u}} (hF : ∀ x < T, F x < T) {b : Cardinal.{u}} (hb : b < T)
    (hE : ∀ t, b < t → t < T → t.IsInaccessible → (∀ x < t, F x < t) → E t) :
    ∃ (t r : Cardinal.{u}) (ht : E t) (hr : E r), b < t ∧ t < r ∧ r < T ∧ t.IsInaccessible ∧
      (∀ x < r, F x < r) ∧
      ∃ j : TypeEmbedding t r (M.X t ht) (M.X r hr), ∀ k, j.map (M.val t ht k) = M.val r hr k := by
  have big := v.1
  have lim := isSuccLimit_ord big.aleph0_lt.le
  let G (x : Ordinal.{u}) : Ordinal.{u} := (max (2 ^ x.card) (F x.card)).ord
  have hG (x) (hx : x < T.ord) : G x < T.ord := by
    have := lt_ord.mp hx
    exact ord_lt_ord.mpr (max_lt (big.isStrongLimit.isStrongPrelimit this) (hF _ this))
  have closed {t : Cardinal.{u}} : (∀ x < t.ord, G x < t.ord) → ∀ x < t, F x < t := fun h x hx ↦ by
    have := ord_lt_ord.mp (h x.ord (ord_lt_ord.mpr hx))
    rw [card_ord] at this
    exact (max_lt_iff.mp this).2
  let c := succ (max ℵ₀ b)
  have hc : c.ord < T.ord := ord_lt_ord.mpr (big.isSuccLimit.succ_lt (max_lt big.aleph0_lt hb))
  -- For every ordinal α < T we choose the height η of the structure with the number α.
  let α (i : T.ord.ToType) : Ordinal.{u} := i.toOrd.val
  have height (i : T.ord.ToType) :
      ∃ η < T.ord, c.ord ≤ η ∧ α i < η ∧ ∀ x ≤ α i, G x < η := by
    let f (x : (succ (α i)).ToType) : Ordinal.{u} := succ (max (max c.ord (α i)) (G x.toOrd.val))
    have lt (x) : f x < T.ord := lim.succ_lt (max_lt (max_lt hc i.toOrd.property)
      (hG _ (x.toOrd.property.trans (lim.succ_lt i.toOrd.property))))
    have few : #(succ (α i)).ToType < T.ord.cof := by
      rw [mk_toType, big.isRegular.cof_ord]
      exact lt_ord.mp (lim.succ_lt i.toOrd.property)
    have le (x) (hx : x ≤ α i) : max (max c.ord (α i)) (G x) < ⨆ x, f x := by
      have := Ordinal.le_iSup f (.mk ⟨x, lt_succ_of_le hx⟩)
      exact (lt_succ _).trans_le (by simpa [f] using this)
    exact ⟨⨆ x, f x, Ordinal.iSup_lt_of_lt_cof few lt,
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le _ le_rfl).le,
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (le _ le_rfl),
      fun x hx ↦ (le_max_right _ _).trans_lt (le x hx)⟩
  choose η lt cη αη room using height
  -- Two of these structures have a map which respects the relations.
  obtain ⟨i, j, ne, e, h⟩ := Vopenka.exists_map v
    (Vopenka.mk_symbols_lt (M := M) big hc hι hK) (mk_ord_toType T)
    (fun i ↦ Vopenka.Domain M (η i)) (fun i ↦ Vopenka.mk_domain_lt big (lt i) hι small)
    fun i ↦ Vopenka.Holds G c.ord (α i) (η i)
  obtain ⟨t, r, ht, hr, ct, tr, rη, tb, cl, m⟩ := Vopenka.exists_typeEmbedding (T := T) (F := G)
    e (cη i) (ord_aleph0.symm.trans_lt (ord_lt_ord.mpr (lt_succ_of_le (le_max_left _ _)))) (αη i)
    (room i) (fun h ↦ ne (Ordinal.ToType.mk.symm.injective (Subtype.ext h)))
    (fun x ↦ ord_le_ord.mpr (le_max_left _ _))
    (fun t a b' k cl ↦ hE t (((le_max_right _ _).trans_lt (lt_succ _)).trans_le (ord_le_ord.mp a))
      (ord_lt_ord.mp b') k (closed cl)) (lt i).le (lt j).le h
  exact ⟨t, r, ht, hr, ((le_max_right _ _).trans_lt (lt_succ _)).trans_le (ord_le_ord.mp ct), tr,
    ord_lt_ord.mp (rη.trans (lt j)), tb, closed cl, m⟩

/-- All inaccessible cardinals below T which are closed under some function have the property f. -/
def HoldsAtClosurePoints (T : Cardinal.{u}) (f : Cardinal.{u} → Prop) :=
  ∃ F : Cardinal.{u} → Cardinal.{u}, (∀ x < T, F x < T) ∧
    ∀ t < T, t.IsInaccessible → (∀ x < t, F x < t) → f t

/-- Below a Vopěnka cardinal there is a cardinal with such a property. -/
theorem HoldsAtClosurePoints.exists_cardinal {T : Cardinal.{u}} {f : Cardinal.{u} → Prop}
    (h : HoldsAtClosurePoints T f) (v : IsVopenka T) : ∃ t, f t := by
  obtain ⟨F, hF, cl⟩ := h
  have pos := v.1.pos
  obtain ⟨t, -, ht, -⟩ := exists_typeEmbedding v
    (E := f) ⟨PEmpty, fun _ _ ↦ PEmpty.elim, PEmpty, PEmpty.elim, fun _ _ ↦ PEmpty.rec⟩
    (by simpa using pos) (by simpa using pos) (fun _ _ i ↦ i.elim) hF pos
    fun t _ l big c ↦ cl t l big c
  exact ⟨t, ht⟩

end TreeProperty
