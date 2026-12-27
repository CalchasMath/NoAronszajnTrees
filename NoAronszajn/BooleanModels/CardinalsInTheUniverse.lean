module

public import NoAronszajn.BooleanModels.AxiomsInTheUniverse
public import NoAronszajn.ModelsOfZFC.ElementarySetTheory

/-!
# Ordinals and cardinals of the models

Which ordinals of our models are regular cardinals? In V^B some cardinals of V may be collapsed, and
others may have got a shorter cofinality. The information about this is given by Boolean values. For
example, `ontoVal B X Y` is the value of the statement that some partial function maps X onto Y. In
this chapter we show that these values have the expected meaning in the models. As a consequence we
see that every regular cardinal above ω₁ in the model of U is locally a regular cardinal d of V, for
which U contains neither the value of "some a < d is mapped onto d" nor the value of "some a < d is
mapped cofinally into d".

**The idea.** All this is about functions which are defined on an ordinal p of V. Such a function in
the model is given in V by a list of names, one for each i < p, and this list does not depend on U
(`exists_list`). On the other hand, a matrix with values in B gives a function in the model of U if
U contains the value of "this matrix describes a partial function" (`size_of_matrix`).

A second point needs care. An ordinal of the model need not be an ordinal of V. But every ordinal is
locally one. For let x be a name of rank o for an ordinal. By induction we may assume that every
element of x is locally an ordinal below o. Then x is equal to the first ordinal of V which does not
belong to x. It follows that a statement which has a Boolean value is true for all ordinals of the
models if it is true for the ordinals of V below κ (`forall_ordinal`).

## Main definitions

* `pairs`: the name of a relation, that is, of a set of ordered pairs which are given by names.

## Main results

* `size_of_matrix`, `exists_list`: from matrices to functions in the model, and from functions in
  the model to lists of names.
* `size_of_onto`, `onto_of_size`: the size of p is at least that of o if and only if U contains the
  value of "p is mapped onto o".
* `ordinal_of_rank`, `forall_ordinal`: the ordinals of the models are locally ordinals of V.
* `ontoVal_notMem`, `rangeVal_notMem`: if o is a regular cardinal in the model of U, then U contains
  neither the value of "p is mapped onto o" nor that of "p is mapped cofinally into o", for p < o.
* `exists_regular`: an infinite ordinal of V which is a regular cardinal in the model is a regular
  cardinal in V.
* `isOmega_ordIn`, `exists_isOmega1`: the ω and the ω₁ of the model.
-/

@[expose] public section

open Cardinal Order TauCeti.Forcing Set
open scoped Classical Ordinal
universe u
noncomputable section

namespace TreeProperty.BV
open TauCeti.Forcing.BName NoAronszajn

section
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}} {U : Ultra B}
  [k : IsHeight κ B] {o p q : Ordinal.{u}}

/-! ### Names for relations

From names for x and y we obtain a name for the ordered pair (x,y). So a list of fewer than κ pairs
of names gives a name for a relation.
-/

/-- The name of the ordered pair (x,y). -/
def ordered (x y : Names κ B) : Names κ B := unordered (unordered x x) (unordered x y)

/-- In every model this name denotes the ordered pair of x and y. -/
theorem isPair_ordered (x y : Names κ B) :
    IsPair Mem (obj U (ordered x y)) (obj U x) (obj U y) := by
  have eq {x y : Names κ B} {t : Model κ U} : t = obj U (unordered x y) ↔
      ∀ z, Mem z t ↔ z = obj U x ∨ z = obj U y := ⟨fun e ↦ e ▸ mem_unordered x y,
    fun h ↦ ext fun s ↦ (h s).trans (mem_unordered x y s).symm⟩
  exact fun t ↦ by simp only [ordered, mem_unordered, eq, or_self]

/-- The name of the relation to which the pair (f i, g i) belongs with the value w i. -/
def pairs {I : Type u} (f g : I → Names κ B) (w : I → B) : Names κ B :=
  family (fun i ↦ ordered (f i) (g i)) w

variable {I : Type u} (size : #I < κ) {f g : I → Names κ B} {w : I → B}

include size in
/-- If the value w i belongs to U, then the pair (f i, g i) belongs to the relation. -/
theorem rel_pairs (i : I) (h : w i ∈ U) :
    Rel Mem (obj U (pairs f g w)) (obj U (f i)) (obj U (g i)) :=
  ⟨_, isPair_ordered _ _, mem_family size (f := fun i ↦ ordered (f i) (g i)) i h⟩

include size in
/-- A statement which has a Boolean value is true for all pairs in the relation if it is true for
the pairs (f i, g i), each on w i. -/
theorem forall_pairs {S : (U : Ultra B) → Model κ U → Model κ U → Prop}
    (h : ∀ i V, w i ∈ V → S V (obj V (f i)) (obj V (g i))) {x y : Model κ U}
    (r : Rel Mem (obj U (pairs f g w)) x y)
    (v : ∀ x y, HasValue fun U ↦ S U (obj U x) (obj U y) := by has_value) : S U x y := by
  obtain ⟨p, hp, m⟩ := r
  revert x y
  apply forall_family size ?_ m
  intro i V hi x y hp
  obtain ⟨rfl, rfl⟩ := (model_zfc κ V).inj hp (isPair_ordered (f i) (g i))
  exact h i V hi

/-! ### Matrices, lists of names and sizes

Let p < κ be an ordinal of V. We compare three ways to say that a class P of the model has size at
most p. In the model there is an enumeration of P with indices in p. In V there is a list of names,
one for each i < p, which covers P. And if P is given by names h y, for y ∈ Y, then there is a
matrix which describes a partial function from p onto Y.
-/

omit k in
/-- If U contains the value of "f is a partial function", then U chooses at most one value at x. -/
theorem eq_of_functionVal {X Y : Type u} {f : X → Y → B} {x : X} {y z : Y} (one : functionVal f ∈ U)
    (h : f x y ∈ U) (h' : f x z ∈ U) : y = z := by_contra fun n ↦
  Ultra.compl_mem.mp (U.up (functionVal_le f x n) one) (Ultra.inf_mem.mpr ⟨h, h'⟩)

/-- Let f be a matrix which describes a partial function from p to Y on U, and let h y be names.
Then the set of all h y for which y is a value of the function has size at most p. -/
theorem size_of_matrix (hp : p < κ.ord) {Y : Type u} (hY : #Y < κ) (h : Y → Names κ B)
    (f : p.ToType → Y → B) (one : functionVal f ∈ U) :
    SizeAtMost Mem (ordIn κ U p) fun z ↦ Mem z (obj U (family h fun y ↦ ⨆ x, f x y)) := by
  have size : #(p.ToType × Y) < κ :=
    prod_small k.large.le (mk_toType_lt hp) hY
  let e (z : p.ToType × Y) : Names κ B := check z.1
  let h' (z : p.ToType × Y) : Names κ B := h z.2
  refine ⟨obj U (pairs h' e fun z ↦ f z.1 z.2), fun z m ↦ ?_, fun j z z' _ _ m m' ↦ ?_⟩
  · apply forall_family hY ?_ m
    intro y V l
    apply by_cases_iSup ?_ l
    exact fun x V l ↦ ⟨_, ordIn_mem hp x.toOrd.2, rel_pairs size (f := h') (g := e) (x, y) l⟩
  revert one z'
  refine forall_pairs (S := fun U z j ↦ functionVal f ∈ U → ∀ z', Mem z' (obj U (family h _)) →
    Rel Mem (obj U (pairs h' e _)) z' j → z = z') size ?_ m
  rintro ⟨x, y⟩ V l one z' - m
  -- We consider two pairs (y,x) and (y',x') which belong to the relation, with x = x'.
  obtain ⟨j, e'⟩ : ∃ j, j = obj V (e (x, y)) := ⟨_, rfl⟩
  rw [← e'] at m
  revert one l e'
  apply forall_pairs size ?_ m
  rintro ⟨x', y'⟩ V l' l one e'
  obtain rfl : x = x' := Ordinal.ToType.mk.symm.injective
    (Subtype.ext (ordIn_injective (x'.toOrd.2.trans hp) (x.toOrd.2.trans hp) e'.symm))
  exact congrArg (fun y ↦ obj V (h y)) (eq_of_functionVal one l l')

/-- Let P be a class of the models which has a Boolean value for all names. Then there is a list g
of names with indices in p such that, for every ultrafilter U for which P has size at most p, the
names on the list cover P. (Note that the list does not depend on U.) -/
theorem exists_list {P : (U : Ultra B) → Model κ U → Prop}
    (hP : ∀ x, HasValue fun U ↦ P U (obj U x)) (hp : p < κ.ord) :
    ∃ g : p.ToType → Names κ B, ∀ U, SizeAtMost Mem (ordIn κ U p) (P U) →
      ∀ z, P U z → Mem z (obj U (family g ⊤)) := by
  -- We choose names for an enumeration r of P and for the elements with the index i, for all i < p.
  obtain ⟨r, hr⟩ := exists_name (S := fun U r ↦
    (∀ x, P U x → ∃ j, Mem j (ordIn κ U p) ∧ Rel Mem r x j) ∧
      ∀ j x y, P U x → P U y → Rel Mem r x j → Rel Mem r y j → x = y) (by has_value)
  choose g hg using fun i : p.ToType ↦ exists_name (S := fun U z ↦
    P U z ∧ Rel Mem (obj U r) z (ordIn κ U i)) (by has_value)
  refine ⟨g, fun U s z hz ↦ ?_⟩
  have en := hr U s
  obtain ⟨j, hj, m⟩ := en.1 z hz
  clear s
  revert z en
  apply forall_lt hp ?_ hj
  intro q hq V z hz en m
  -- The name g i, for i = q, denotes an element of P with the index q. There is only one.
  let i : p.ToType := Ordinal.ToType.mk ⟨q, hq⟩
  have ei : (i : Ordinal.{u}) = q := by simp [i]
  obtain ⟨a, b⟩ := hg i V ⟨_, hz, ei ▸ m⟩
  rw [en.2 _ _ _ hz a m (ei ▸ b)]
  exact mem_family (mk_toType_lt hp) i V.top_mem

/-! ### The Boolean values of the statements about functions

The values `ontoVal B X Y` and `rangeVal B X R` say that a function with a certain range exists. We
show what this means in the models, if X is an ordinal p of V and the elements of Y have names h y.
-/

/-- Let R' be a relation of the models with R' (h y) (h z) for all y and z with R y z. If U contains
the value of "there is a partial function from p to Y such that every y is related by R to some
value", then in the model there is a set A of size at most p of elements h z such that every h y is
related by R' to some element of A. -/
theorem exists_range (hp : p < κ.ord) {Y : Type u} (hY : #Y < κ) (h : Y → Names κ B)
    {R : Y → Y → Prop} (R' : (U : Ultra B) → Model κ U → Model κ U → Prop)
    (hh : ∀ y z, R y z → ∀ U, R' U (obj U (h y)) (obj U (h z)))
    (m : rangeVal B p.ToType R ∈ U)
    (hR : ∀ x y, HasValue fun U ↦ R' U (obj U x) (obj U y) := by has_value) :
    ∃ A, SizeAtMost Mem (ordIn κ U p) (fun z ↦ Mem z A) ∧
      (∀ z, Mem z A → Mem z (obj U (family h ⊤))) ∧
      ∀ y, Mem y (obj U (family h ⊤)) → ∃ z, Mem z A ∧ R' U y z := by
  apply by_cases_iSup ?_ m
  intro f V m
  obtain ⟨one, all⟩ := Ultra.inf_mem.mp m
  refine ⟨_, size_of_matrix hp hY h (fun x y ↦ f (x, y)) one, fun z m ↦ ?_, fun y m ↦ ?_⟩
  · apply forall_family hY ?_ m
    exact fun y V _ ↦ mem_family hY y V.top_mem
  revert all
  apply forall_family hY ?_ m
  intro y V _ m
  have m := V.up (iInf_le _ y) m
  rw [iSup_comm] at m
  apply by_cases_iSup ?_ m
  intro z V m
  rw [iSup_comm] at m
  apply by_cases_iSup ?_ m
  exact fun r V m ↦ ⟨_, mem_family hY z m, hh y z r V⟩

/-- If U contains the value of "p is mapped onto Y", then the set of all h y has size at most p. -/
theorem size_of_onto (hp : p < κ.ord) {Y : Type u} (hY : #Y < κ) (h : Y → Names κ B)
    (m : ontoVal B p.ToType Y ∈ U) :
    SizeAtMost Mem (ordIn κ U p) (fun z ↦ Mem z (obj U (family h ⊤))) := by
  obtain ⟨A, a, -, b⟩ := exists_range hp hY h (R := (· = ·)) (fun _ y z ↦ y = z)
    (fun y z e _ ↦ e ▸ rfl) m
  exact a.mono fun x m ↦ by obtain ⟨z, hz, rfl⟩ := b x m; exact hz

/-- If o has size at most p in the model, then U contains the value of "p is mapped onto o". -/
theorem onto_of_size (hp : p < κ.ord) (ho : o < κ.ord)
    (h : SizeAtMost Mem (ordIn κ U p) (fun z ↦ Mem z (ordIn κ U o))) :
    ontoVal B p.ToType o.ToType ∈ U := by
  obtain ⟨g, hg⟩ := exists_list (B := B) (P := fun U z ↦ Mem z (ordIn κ U o)) (by has_value) hp
  let e (i : o.ToType) : Names κ B := check i
  -- The entry of the matrix at (i,j) is the value of "g i is equal to j".
  refine U.up (le_iSup_of_le (fun p ↦ eqVal (g p.1).1 (e p.2).1) le_rfl)
    (Ultra.inf_mem.mpr ⟨U.up ?_ U.top_mem, ?_⟩)
  · refine le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun z ↦ le_iInf fun n ↦
      le_iff_ultra.mpr fun V _ ↦ Ultra.compl_mem.mpr fun m ↦ n ?_
    obtain ⟨a, b⟩ := Ultra.inf_mem.mp m
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext (ordIn_injective (z.toOrd.2.trans ho)
      (y.toOrd.2.trans ho) ((obj_eq.mpr a).symm.trans (obj_eq.mpr b))))
  refine iInf_mem (H := fun U ↦ SizeAtMost Mem (ordIn κ U p) fun z ↦ Mem z (ordIn κ U o))
    (fun y V h ↦ ?_) h
  have m := (mem_family_iff (mk_toType_lt hp) (y := e y)).mp (hg V h _ (ordIn_mem ho y.toOrd.2))
  refine V.up (iSup_mono fun x ↦ le_iSup_of_le y (le_iSup_of_le rfl ?_)) m
  rw [eqVal_comm]
  exact inf_le_right

/-- Let P have size at most q in the model, and suppose that U contains the value of "p is mapped
onto q". Then P has size at most p. -/
theorem size_trans {P : (U : Ultra B) → Model κ U → Prop} (hp : p < κ.ord) (hq : q < κ.ord)
    (m : ontoVal B p.ToType q.ToType ∈ U) (s : SizeAtMost Mem (ordIn κ U q) (P U))
    (hP : ∀ x, HasValue fun U ↦ P U (obj U x) := by has_value) :
    SizeAtMost Mem (ordIn κ U p) (P U) := by
  obtain ⟨g, hg⟩ := exists_list hP hq
  exact (size_of_onto hp (mk_toType_lt hq) g m).mono (hg U s)

/-- The ordinal o is the set which is given by the names of all i < o. -/
theorem ordIn_eq_family (o : Ordinal.{u}) :
    ordIn κ U o = obj U (family (fun i : o.ToType ↦ check i) ⊤) := by
  rw [ordIn, check]

/-! ### The ordinals of the models

The ordinals of V below κ are ordinals of the models. Conversely, every ordinal of a model is
locally an ordinal of V. We prove it by induction on the rank of its name.
-/

/-- An ordinal of V below κ is an ordinal of the model. -/
theorem isOrdinal_ordIn (h : o < κ.ord) : IsOrdinal Mem (ordIn κ U o) := by
  have t {q : Ordinal.{u}} (h : q < κ.ord) (V : Ultra B) : IsTransitive Mem (ordIn κ V q) := by
    intro y m
    apply forall_lt h ?_ m
    exact fun r hr V z m ↦ ordIn_mono hr.le h m
  refine ⟨t h U, fun y m ↦ ?_⟩
  apply forall_lt h ?_ m
  exact fun q hq V ↦ t (hq.trans h) V

/-- Let x be a small name whose rank is less than κ. If x denotes an ordinal in a model, then in
this model it is an element of o + 1, where o is the rank of x. -/
theorem ordinal_of_rank (x : Names κ B) (r : x.1.rank < κ.ord) (hx : IsOrdinal Mem (obj U x)) :
    Mem (obj U x) (ordIn κ U (succ x.1.rank)) := by
  induction e : x.1.rank using WellFoundedLT.induction generalizing x U with
  | ind o ih =>
    subst e
    have r' := (isSuccLimit_height κ B).succ_lt r
    -- By the induction hypothesis every element of x is an element of the rank of x.
    have sub : ∀ z, Mem z (obj U x) → Mem z (ordIn κ U x.1.rank) := by
      intro z m
      revert hx
      apply forall_mem ?_ m
      intro i V hi hx
      have l := rank_child_lt x.1 i
      exact ordIn_mono (succ_le_of_lt l) r (ih _ l (child x i) (l.trans r)
        (hx.mem (child_mem hi)) rfl)
    -- Let p be the first ordinal which does not belong to x. We claim that x is equal to p.
    let g (p : (succ x.1.rank).ToType) : B := (memVal (check (κ := κ) p).1 x.1)ᶜ
    have some : (⨆ p, firstPart g p) ∈ U := by
      rw [firstPart_sup]
      refine U.up (le_iSup g (Ordinal.ToType.mk ⟨x.1.rank, mem_Iio.mpr (lt_succ _)⟩))
        (Ultra.compl_mem.mpr fun m ↦ ?_)
      have m := sub _ (obj_mem.mpr m)
      simp only [OrderIso.symm_apply_apply] at m
      exact not_mem_self _ m
    revert hx sub
    apply by_cases_iSup ?_ some
    intro p V m hx sub
    have hp := p.toOrd.2.trans r'
    suffices e : obj V x = ordIn κ V p from e ▸ ordIn_mem r' p.toOrd.2
    refine ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hz' := sub z hz
      clear sub
      revert hx m hz
      apply forall_lt r ?_ hz'
      intro q hq V m hx hz
      -- An element q ≥ p of x would imply that p ∈ x.
      have no : ¬Mem (ordIn κ V p) (obj V x) := fun k ↦
        Ultra.compl_mem.mp (V.up (firstPart_le g p) m) (obj_mem.mp k)
      rcases lt_trichotomy q (p : Ordinal.{u}) with l | l | l
      · exact ordIn_mem hp l
      · exact (no (l ▸ hz)).elim
      exact (no (hx.1 _ hz _ (ordIn_mem (hq.trans r) l))).elim
    clear hx sub
    revert m
    apply forall_lt hp ?_ hz
    intro q hq V m
    let j : (succ x.1.rank).ToType := Ordinal.ToType.mk ⟨q, hq.trans p.toOrd.2⟩
    have ej : (j : Ordinal.{u}) = q := by simp [j]
    have lt : j < p := by
      rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
      exact Subtype.coe_lt_coe.mp (ej ▸ hq)
    have := V.up (firstPart_le_compl g lt) m
    rw [compl_compl, ej] at this
    exact obj_mem.mpr this

/-- A statement which has a Boolean value is true for all ordinals of the models if it is true for
the ordinals of V below κ. -/
theorem forall_ordinal {S : (U : Ultra B) → Model κ U → Prop}
    (h : ∀ o < κ.ord, ∀ U, S U (ordIn κ U o)) {x : Model κ U} (hx : IsOrdinal Mem x)
    (v : ∀ x, HasValue fun U ↦ S U (obj U x) := by has_value) : S U x := by
  revert hx
  apply forall_of_rank ?_ x
  intro x r V hx
  have l := (isSuccLimit_height κ B).succ_lt r
  apply forall_lt l ?_ (ordinal_of_rank ⟨x, .of_rank r⟩ r hx)
  exact fun p hp ↦ h p (hp.trans l)

/-! ### Regular cardinals

Let o be an ordinal of V which is a regular cardinal in the model of U. Then U does not contain the
value of "p is mapped onto o" for any p < o, nor that of "p is mapped cofinally into o". Since every
function of V has the value 1, it follows that o is a regular cardinal in V. So forcing does not
create regular cardinals.
-/

/-- If o is a cardinal in the model, then U does not contain the value of "p is mapped onto o" for
any p < o. -/
theorem ontoVal_notMem (h : o < κ.ord) (c : IsCardinal Mem (ordIn κ U o)) (l : p < o) :
    ontoVal B p.ToType o.ToType ∉ U := fun m ↦
  c.2 _ (ordIn_mem h l) ((model_zfc κ U).injects_of_sizeAtMost (isOrdinal_ordIn (l.trans h)) (by
    rw [ordIn_eq_family o]
    exact size_of_onto (l.trans h) (mk_toType_lt h) _ m))

/-- If o is a regular cardinal in the model, then U does not contain the value of "p is mapped
cofinally into o" for any p < o. -/
theorem rangeVal_notMem (h : o < κ.ord) (c : IsRegular Mem (ordIn κ U o)) (l : p < o) :
    rangeVal B p.ToType ((· ≤ ·) : o.ToType → o.ToType → Prop) ∉ U := by
  intro m
  -- In the model there is a set A of size at most p such that every y ∈ o satisfies y ≤ x for some
  -- x ∈ A. So there is a relation r which assigns to every x ∈ A an index in p.
  obtain ⟨A, ⟨r, cov, one⟩, a, b⟩ := exists_range (l.trans h) (mk_toType_lt h)
    (fun i : o.ToType ↦ check i) (R := (· ≤ ·)) (fun _ y z ↦ Mem y z ∨ y = z) (fun y z e V ↦ by
      rcases e.lt_or_eq with e | rfl
      · exact .inl (ordIn_mem (z.toOrd.2.trans h) (Ordinal.ToType.mk.symm.lt_iff_lt.mpr e))
      exact .inr rfl) m
  rw [← ordIn_eq_family] at a b
  -- The function f sends an index to the element of A with this index, or to a fixed e if there is
  -- none.
  have z := model_zfc κ U
  obtain ⟨e, he⟩ := c.2.1.2.1
  obtain ⟨f, hf, g⟩ := z.function ![r, A, e] (P := fun q j x ↦ (Mem x (q 1) ∧ Rel Mem (q 0) x j) ∨
      (∀ x', Mem x' (q 1) → ¬Rel Mem (q 0) x' j) ∧ x = q 2) (by one_formula [OneFormula.rel _ _ _])
    (ordIn κ U p) (ordIn κ U o) fun j _ ↦ by
      by_cases ex : ∃ x, Mem x A ∧ Rel Mem r x j
      · obtain ⟨x, hx, rx⟩ := ex
        refine ⟨x, ⟨a x hx, .inl ⟨hx, rx⟩⟩, fun x' ⟨_, h'⟩ ↦ ?_⟩
        rcases h' with ⟨hx', rx'⟩ | ⟨no, _⟩
        · exact one j x' x hx' hx rx' rx
        exact (no x hx rx).elim
      refine ⟨e, ⟨he, .inr ⟨fun x hx rx ↦ ex ⟨x, hx, rx⟩, rfl⟩⟩, fun x' ⟨_, h'⟩ ↦ ?_⟩
      exact h'.elim (fun h' ↦ (ex ⟨x', h'⟩).elim) And.right
  -- This function is bounded by some b' ∈ o, but A has an element x ≥ b'.
  obtain ⟨b', hb, bd⟩ := c.2.2 _ f (ordIn_mem h l) hf
  obtain ⟨x, hx, le⟩ := b b' hb
  obtain ⟨j, hj, rj⟩ := cov x hx
  have lt : Mem x b' := bd j x ((g j x).mpr ⟨hj, a x hx, .inl ⟨hx, rj⟩⟩)
  rcases le with le | rfl
  · exact z.asymm lt le
  exact not_mem_self _ lt

/-- If an infinite ordinal o of V is a regular cardinal in a model, then it is a regular cardinal in
V. -/
theorem exists_regular (h : o < κ.ord) (inf : ω ≤ o) (c : IsRegular Mem (ordIn κ U o)) :
    ∃ d : Cardinal.{u}, d.IsRegular ∧ o = d.ord := by
  -- If o were larger than its cardinality, then o would not be a cardinal in the model.
  obtain ⟨d, rfl⟩ : ∃ d : Cardinal.{u}, o = d.ord := by
    refine ⟨o.card, by_contra fun n ↦ ?_⟩
    exact ontoVal_notMem h c.1 ((ord_card_le o).lt_of_ne' n) (U.up (ontoVal_of_le
      ((mk_toType o).trans (mk_ord_toType o.card).symm).le).ge U.top_mem)
  have inf : ℵ₀ ≤ d := by simpa using Ordinal.card_le_card inf
  refine ⟨d, ⟨inf, by_contra fun n ↦ ?_⟩, rfl⟩
  -- If d had a cofinal sequence of length less than d, then d would not be regular in the model.
  obtain ⟨f, hf⟩ := cofinal_list inf
  exact rangeVal_notMem h c (ord_lt_ord.mpr (not_le.mp n)) (U.up
    (rangeVal_of_graph (fun x y ↦ f x = y) (fun _ _ _ a b ↦ a.symm.trans b) fun y ↦
    (hf y).imp fun x l ↦ ⟨f x, rfl, l.le⟩).ge U.top_mem)

/-! ### The first uncountable cardinal

The ω of the model is the ω of V, but the ω₁ of V may be countable in the model. That there is some
uncountable ordinal follows from Cantor's theorem: fewer than κ names suffice for all subsets of ω.
-/

/-- The ordinal ω is less than the height. -/
theorem omega_lt_height (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B]
    [k : IsHeight κ B] : (ℵ₀ : Cardinal.{u}).ord < κ.ord :=
  ord_lt_ord.mpr k.large

/-- The ordinal ω of V is the ω of the model. -/
theorem isOmega_ordIn : IsOmega Mem (ordIn κ U (ℵ₀ : Cardinal.{u}).ord) := by
  have h := omega_lt_height κ B
  have lim : IsSuccLimit (ℵ₀ : Cardinal.{u}).ord := isSuccLimit_ord le_rfl
  refine ⟨⟨isOrdinal_ordIn h, ⟨_, ordIn_mem h lim.bot_lt⟩, fun i m ↦ ?_⟩, fun z m ↦ ?_⟩
  · apply forall_lt h ?_ m
    exact fun q hq V ↦ ⟨_, ordIn_mem h (lim.succ_lt hq), ordIn_mem ((lim.succ_lt hq).trans h)
      (lt_succ q)⟩
  apply forall_lt h ?_ m
  rintro q hq V ⟨_, ⟨z, hz⟩, co⟩
  -- A natural number is 0 or a successor, and so it is not a limit ordinal.
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (ord_aleph0 ▸ hq)
  rcases n with _ | n
  · apply forall_lt (S := fun _ _ ↦ False) (hq.trans h) ?_ hz
    exact fun p hp ↦ by simp at hp
  have l : (n : Ordinal.{u}) < (n + 1 : ℕ) := Nat.cast_lt.mpr n.lt_succ_self
  obtain ⟨z, hz, m⟩ := co _ (ordIn_mem (hq.trans h) l)
  revert m
  change ¬_
  apply forall_lt (hq.trans h) ?_ hz
  intro p hp V m
  have a := (ordIn_mem_iff (hp.trans (hq.trans h)) (l.trans (hq.trans h))).mp m
  rw [Nat.cast_succ, ← succ_eq_add_one, lt_succ_iff] at hp
  exact (a.trans_le hp).false

/-- Let o < κ be an ordinal of V, and let U contain the value of "every ordinal below o is
countable". Then every element of o is countable in the model. -/
theorem countable_of_covers (h : o < κ.ord)
    (m : (⨅ j : o.ToType, ontoVal B (Idx ℵ₀) (j : Ordinal.{u}).ToType) ∈ U) {x : Model κ U}
    (hx : Mem x (ordIn κ U o)) : Injects Mem x (ordIn κ U (ℵ₀ : Cardinal.{u}).ord) := by
  revert m
  apply forall_lt h ?_ hx
  intro q hq V m
  have l := omega_lt_height κ B
  refine (model_zfc κ V).injects_of_sizeAtMost (isOrdinal_ordIn l) ?_
  rw [ordIn_eq_family q]
  let j : o.ToType := Ordinal.ToType.mk ⟨q, hq⟩
  have e : (j : Ordinal.{u}) = q := by simp [j]
  exact size_of_onto l (mk_toType_lt (hq.trans h)) _ (e ▸ V.up (iInf_le _ j) m)

/-- In every model there is a first uncountable ordinal. -/
theorem exists_isOmega1 (κ : Cardinal.{u}) (U : Ultra B) [IsHeight κ B] :
    ∃ a : Model κ U, IsOmega1 Mem a ∧ ¬Injects Mem a (ordIn κ U (ℵ₀ : Cardinal.{u}).ord) := by
  have l := omega_lt_height κ B
  -- Let x be the power set of ω. By `exists_covering` there is some m < κ such that m names suffice
  -- for all elements of x.
  suffices ∀ x : Model κ U, (∀ s, (∀ u, Mem u s → Mem u (ordIn κ U (ℵ₀ : Cardinal.{u}).ord)) →
      Mem s x) → ∃ a, IsOrdinal Mem a ∧ ¬Injects Mem a (ordIn κ U (ℵ₀ : Cardinal.{u}).ord) by
    obtain ⟨x, hx⟩ := (model_zfc κ U).powerset (ordIn κ U (ℵ₀ : Cardinal.{u}).ord)
    obtain ⟨a, ha, n⟩ := this x fun s ↦ (hx s).mpr
    exact (model_zfc κ U).exists_isOmega1 isOmega_ordIn ha n
  intro x
  apply forall_of_rank ?_ x
  intro x r V all
  obtain ⟨f, hf⟩ := exists_covering (B := B) r
  revert all
  apply by_cases_iSup ?_ (V.up hf.ge V.top_mem)
  intro m V c all
  -- If m were countable, then there would be only countably many subsets of ω.
  refine ⟨_, isOrdinal_ordIn m.toOrd.2, fun i ↦ (model_zfc κ V).cantor _ (size_trans
    (P := fun U s ↦ ∀ u, Mem u s → Mem u (ordIn κ U (ℵ₀ : Cardinal.{u}).ord)) l m.toOrd.2
      (onto_of_size l m.toOrd.2 ((model_zfc κ V).sizeAtMost_of_injects i)) ?_)⟩
  have size := mk_predecessors_lt κ m
  refine (size_of_onto m.toOrd.2 size (fun i : Iio m ↦ f i.1)
    (V.up (ontoVal_of_le (by rw [mk_toType, mk_predecessors])).ge V.top_mem)).mono fun s hs ↦ ?_
  have hs := all s hs
  clear all
  revert c
  apply forall_mem (x := (⟨x, .of_rank r⟩ : Names κ B)) ?_ hs
  intro i W _ c
  apply by_cases_iSup ?_ (W.up (coverVal_le (child ⟨x, .of_rank r⟩ i) (rank_child_lt x i)) c)
  intro j W e
  rw [obj_eq.mpr e]
  exact mem_family size (f := fun i : Iio m ↦ f i.1) j W.top_mem

end

end TreeProperty.BV
