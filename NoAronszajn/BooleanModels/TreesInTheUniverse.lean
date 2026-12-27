module

public import NoAronszajn.BooleanModels.CardinalsInTheUniverse
public import NoAronszajn.BooleanModels.Goodness
public import NoAronszajn.ModelsOfZFC.HeightsOfNodes

/-!
# Trees in the models

Let d be a cardinal of V which is a regular cardinal in the model of an ultrafilter U. Suppose that
U contains the value of "every tree with nodes in d × a has a cofinal branch", for some cardinal a <
d of V such that in the model every ordinal below d has size at most a. In this chapter we show that
then there is no d-Aronszajn tree in the model.

**The idea.** Let a d-tree in the model be given. Its nodes are arbitrary sets, about which we know
nothing. Every level has size less than d, hence size at most a. So the nodes of height i are
covered by a list of names g i v, for v < a, and we choose such lists for all levels at once, in V.
Now we replace a node by its index. A node may occur several times on its list, and we use only its
first occurrence; which one this is depends on U. In this way we obtain a matrix with values in B,
which describes a tree with nodes in d × a wherever the given sets are a tree. By assumption this
tree has a cofinal branch. The names g i v of the elements (i,v) of the branch form a linearly
ordered set of nodes of the given tree, whose heights are unbounded in d, and this gives us a
cofinal branch.

## Main definitions

* `IsTreeOn`, `IsBranchOn`: the conditions on a tree and on a cofinal branch, for the entries of the
  matrices which belong to an ultrafilter.
* `matrixOf`: the matrix which describes a given tree of the model.

## Main results

* `le_treeVal`, `IsBranchOn.of_mem`: the conditions on a tree and on a branch in terms of
  ultrafilters.
* `exists_branch`: the tree has a cofinal branch in the model.
* `not_isAronszajn`: there is no d-Aronszajn tree in the model.
-/

@[expose] public section

open Cardinal Order TauCeti.Forcing Set
open scoped Classical Ordinal
universe u
noncomputable section

namespace TreeProperty.BV
open TauCeti.Forcing.BName NoAronszajn

variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}} {U : Ultra B}
  [k : IsHeight κ B] {o p q : Ordinal.{u}}

/-! ### The statements have Boolean values

"T with R is a tree" and "T with R is an x-Aronszajn tree" are statements of the language of set
theory about names, and so they have Boolean values.
-/

/-- The statement that T with the relation R is a tree has a Boolean value. -/
theorem isTree_hasValue (T R : Names κ B) : HasValue fun U ↦ IsTree Mem (obj U T) (obj U R) := by
  simp only [isTree_iff]
  has_value

/-- The statement that T with the relation R is an x-Aronszajn tree has a Boolean value. -/
theorem isAronszajn_hasValue (x T R : Names κ B) :
    HasValue fun U ↦ IsAronszajn Mem (obj U x) (obj U T) (obj U R) :=
  .and (.and (isTree_hasValue T R) (by has_value)) (by has_value)

/-! ### The conditions on a tree and on a branch in terms of ultrafilters

The values of "t describes a tree" and of "f describes a cofinal branch of t" were defined as meets.
We list the conditions which hold for an ultrafilter that contains such a value. Conversely, if the
conditions on a tree hold for all ultrafilters which contain an element e of B, then e is at most
the value of "t describes a tree".
-/

section
variable {D V : Type u} [PartialOrder D]

/-- The conditions on a tree, for the entries which belong to the ultrafilter U. -/
structure IsTreeOn (t : TreeMatrix B D V) (U : Ultra B) : Prop where
  level : ∀ i, (⨆ v, t (.inl (i, v))) ∈ U
  source : ∀ x y, t (.inr (x, y)) ∈ U → t (.inl x) ∈ U
  pred : ∀ i y, i < y.1 → t (.inl y) ∈ U → (⨆ v, t (.inr ((i, v), y))) ∈ U
  trans : ∀ x y z, t (.inr (x, y)) ∈ U → t (.inr (y, z)) ∈ U → t (.inr (x, z)) ∈ U
  compare : ∀ x y z, x.1 < y.1 → t (.inr (x, z)) ∈ U → t (.inr (y, z)) ∈ U → t (.inr (x, y)) ∈ U
  unique : ∀ x y z, x.1 = y.1 → t (.inr (x, z)) ∈ U → t (.inr (y, z)) ∈ U → x = y

/-- The conditions on a cofinal branch, for the entries which belong to the ultrafilter U. -/
structure IsBranchOn (t : TreeMatrix B D V) (f : D × V → B) (U : Ultra B) : Prop where
  high : ∀ i, (⨆ x, ⨆ _ : i < x.1, f x) ∈ U
  node : ∀ x, f x ∈ U → t (.inl x) ∈ U
  unique : ∀ x y, x.1 = y.1 → f x ∈ U → f y ∈ U → x = y
  link : ∀ x y, x.1 < y.1 → f x ∈ U → f y ∈ U → t (.inr (x, y)) ∈ U

/-- If the conditions on a tree hold for all ultrafilters which contain e, then e is at most the
value of "t describes a tree". -/
theorem le_treeVal {t : TreeMatrix B D V} {e : B} (h : ∀ U : Ultra B, e ∈ U → IsTreeOn t U) :
    e ≤ treeVal t := by
  simp only [treeVal, le_inf_iff, le_iInf_iff]
  simp only [le_iff_ultra, Ultra.imp_mem, Ultra.inf_mem, Ultra.compl_mem, and_imp, not_and]
  exact ⟨⟨⟨⟨⟨fun i U k ↦ (h U k).level i, fun x y U k ↦ (h U k).source x y⟩,
    fun i y l U k ↦ (h U k).pred i y l⟩, fun x y z U k ↦ (h U k).trans x y z⟩,
    fun x y z l U k ↦ (h U k).compare x y z l⟩, fun x y z l n U k u w ↦
    n ((h U k).unique x y z l u w)⟩

/-- If the value of "f describes a cofinal branch of t" belongs to U, then the conditions on a
cofinal branch hold for U. -/
theorem IsBranchOn.of_mem {t : TreeMatrix B D V} {f : D × V → B} (m : branchVal t f ∈ U) :
    IsBranchOn t f U := by
  simp only [branchVal, Ultra.inf_mem] at m
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := m
  refine ⟨fun i ↦ U.up (iInf_le _ i) a, fun x ↦ Ultra.imp_mem.mp (U.up (iInf_le _ x) b),
    fun x y e hx hy ↦ by_contra fun n ↦ ?_, fun x y l hx hy ↦ ?_⟩
  · exact Ultra.compl_mem.mp (U.up ((iInf_le _ x).trans ((iInf_le _ y).trans (iInf_le _ ⟨e, n⟩))) c)
      (Ultra.inf_mem.mpr ⟨hx, hy⟩)
  · exact Ultra.imp_mem.mp (U.up ((iInf_le _ x).trans ((iInf_le _ y).trans (iInf_le _ l))) d)
      (Ultra.inf_mem.mpr ⟨hx, hy⟩)

end

/-! ### The matrix of a tree

Let T and R be names, let o and p be ordinals of V, and let g i be a list of names with indices in
p, for every i < o. We define the matrix which belongs to these data. It uses the name g i v only
where it denotes a node of height i which is not equal to an earlier name on the same list.
-/

section
variable (T R : Names κ B) (g : o.ToType → p.ToType → Names κ B)

/-- In the model of U the element x is a node of height a. -/
abbrev IsNodeAt (U : Ultra B) (a x : Model κ U) : Prop :=
  Mem x (obj U T) ∧ HasHeight Mem (obj U T) (obj U R) x a

/-- The value of "g i v is a node of height i, and it is not equal to an earlier name g i w". -/
def firstNode (x : o.ToType × p.ToType) : B :=
  val (fun U ↦ IsNodeAt T R U (ordIn κ U x.1) (obj U (g x.1 x.2))) ⊓
    ⨅ w : Iio x.2, (eqVal (g x.1 w).1 (g x.1 x.2).1)ᶜ

/-- The matrix which describes the tree given by T and R on the indices of the names g i v. -/
def matrixOf : TreeMatrix B o.ToType p.ToType :=
  Sum.elim (firstNode T R g) fun x ↦ firstNode T R g x.1 ⊓ firstNode T R g x.2 ⊓
    val fun U ↦ Rel Mem (obj U R) (obj U (g x.1.1 x.1.2)) (obj U (g x.2.1 x.2.2))

variable {T R g}

/-- If U contains the value `firstNode` for (i,v), then g i v is a node of height i in the model. -/
theorem firstNode_mem {x : o.ToType × p.ToType} (h : firstNode T R g x ∈ U) :
    IsNodeAt T R U (ordIn κ U x.1) (obj U (g x.1 x.2)) :=
  (HasValue.val_mem (by has_value)).mp (Ultra.inf_mem.mp h).1

/-- Two first names on the same list which are equal in the model have the same index. -/
theorem firstNode_injective {x y : o.ToType × p.ToType} (hx : firstNode T R g x ∈ U)
    (hy : firstNode T R g y ∈ U) (e : x.1 = y.1) (h : obj U (g x.1 x.2) = obj U (g y.1 y.2)) :
    x = y := by
  obtain ⟨i, v⟩ := x
  obtain ⟨j, w⟩ := y
  obtain rfl : i = j := e
  rcases lt_trichotomy v w with c | rfl | c
  · exact (Ultra.compl_mem.mp (U.up (iInf_le _ (⟨v, c⟩ : Iio w)) (Ultra.inf_mem.mp hy).2)
      (obj_eq.mp h)).elim
  · rfl
  exact (Ultra.compl_mem.mp (U.up (iInf_le _ (⟨w, c⟩ : Iio v)) (Ultra.inf_mem.mp hx).2)
    (obj_eq.mp h.symm)).elim

/-- The entry of the matrix for x and y belongs to U if and only if the names of x and y are first
nodes which are related by R in the model. -/
theorem edge_mem {x y : o.ToType × p.ToType} : matrixOf T R g (.inr (x, y)) ∈ U ↔
    firstNode T R g x ∈ U ∧ firstNode T R g y ∈ U ∧
      Rel Mem (obj U R) (obj U (g x.1 x.2)) (obj U (g y.1 y.2)) := by
  rw [matrixOf, Sum.elim_inr, Ultra.inf_mem, Ultra.inf_mem, HasValue.val_mem (by has_value),
    and_assoc]

/-- Suppose that the names g i v cover the node z of height i in the model of U. Then U contains the
value of "z is equal to a first name of this level". -/
theorem exists_firstNode (hp : p < κ.ord) {i : o.ToType} {z : Names κ B}
    (cover : Mem (obj U z) (obj U (family (g i) ⊤)))
    (hz : IsNodeAt T R U (ordIn κ U i) (obj U z)) :
    (⨆ v, firstNode T R g (i, v) ⊓ eqVal z.1 (g i v).1) ∈ U := by
  have m := (mem_family_iff (mk_toType_lt hp)).mp cover
  simp only [Pi.top_apply, top_inf_eq] at m
  rw [← firstPart_sup] at m
  clear cover
  revert hz
  apply by_cases_iSup ?_ m
  intro v V m hz
  have eq : obj V z = obj V (g i v) := obj_eq.mpr (V.up (firstPart_le _ v) m)
  refine V.up (le_iSup_of_le v le_rfl) (Ultra.inf_mem.mpr ⟨Ultra.inf_mem.mpr
    ⟨(HasValue.val_mem (by has_value)).mpr ?_, V.up (le_iInf fun w ↦ le_iff_ultra.mpr
    fun W k ↦ Ultra.compl_mem.mpr fun c ↦ ?_) m⟩, obj_eq.mp eq⟩)
  · exact eq ▸ hz
  refine Ultra.compl_mem.mp (W.up (firstPart_le_compl _ w.2) k) (obj_eq.mp ?_)
  exact (obj_eq.mpr (W.up (firstPart_le _ v) k)).trans (obj_eq.mpr c).symm

end

/-! ### From the tree to its matrix and back

If T with R is an o-tree in the model and the names g i v cover its levels, then the matrix
describes a tree. If a matrix f describes a cofinal branch of it, then the names g i v, each with
the value f (i,v), form a linearly ordered set of nodes whose heights are unbounded.
-/

/-- Let T with the relation R be a tree in the model of U in which every level a ∈ o is not empty
and has size at most p, and suppose that U contains the value of "every tree with nodes in o × p has
a cofinal branch". Then the given tree has a cofinal branch in the model. -/
theorem exists_branch (hp : p < κ.ord) (ho : o < κ.ord) (T R : Names κ B)
    (levels : ∀ a, Mem a (ordIn κ U o) → (∃ x, IsNodeAt T R U a x) ∧
      SizeAtMost Mem (ordIn κ U p) (IsNodeAt T R U a))
    (m : treesVal B o.ToType p.ToType ∈ U) (tree : IsTree Mem (obj U T) (obj U R)) :
    ∃ b, IsCofinalBranch Mem (ordIn κ U o) (obj U T) (obj U R) b := by
  have lt {i j : o.ToType} {V : Ultra B} : Mem (ordIn κ V i) (ordIn κ V j) ↔ i < j :=
    (ordIn_mem_iff (j.toOrd.2.trans ho) (i.toOrd.2.trans ho)).trans
      Ordinal.ToType.mk.symm.lt_iff_lt
  have inside {i : o.ToType} {V : Ultra B} : Mem (ordIn κ V i) (ordIn κ V o) :=
    ordIn_mem ho i.toOrd.2
  -- We choose lists of names which cover the levels, in all models in which the levels are small.
  choose g hg using fun i : o.ToType ↦ exists_list (P := fun U ↦ IsNodeAt T R U (ordIn κ U i))
    (by has_value) hp
  let H (U : Ultra B) : Prop := (∀ a, Mem a (ordIn κ U o) → (∃ x, IsNodeAt T R U a x) ∧
    SizeAtMost Mem (ordIn κ U p) (IsNodeAt T R U a)) ∧ IsTree Mem (obj U T) (obj U R)
  have hH : HasValue H := HasValue.and (by has_value) (isTree_hasValue _ _)
  have cover {V : Ultra B} (h : H V) {i : o.ToType} {x : Names κ B}
      (hx : IsNodeAt T R V (ordIn κ V i) (obj V x)) :
      (⨆ v, firstNode T R g (i, v) ⊓ eqVal x.1 (g i v).1) ∈ V :=
    exists_firstNode hp (hg i V (h.1 _ inside).2 _ hx) hx
  let t : TreeMatrix B o.ToType p.ToType := matrixOf T R g
  have ht : val H ≤ treeVal t := le_treeVal fun V h ↦ by
    replace h := hH.val_mem.mp h
    have tr := h.2
    have zfc := model_zfc κ V
    refine ⟨fun i ↦ ?_, fun x y m ↦ (edge_mem.mp m).1, fun i y l hy ↦ ?_, fun x y z a b ↦ ?_,
      fun x y z l a b ↦ ?_, fun x y z e a b ↦ ?_⟩
    · obtain ⟨x, hx⟩ := (h.1 _ inside).1
      obtain ⟨x, rfl⟩ := obj_surjective x
      exact V.up (iSup_mono fun v ↦ inf_le_left) (cover h hx)
    · have hy' := firstNode_mem hy
      obtain ⟨x, xT, l, hx⟩ := zfc.exists_pred_of_height tr hy'.1 hy'.2 (lt.mpr l)
      obtain ⟨x, rfl⟩ := obj_surjective x
      have m := cover h ⟨xT, hx⟩
      clear h tr xT hx zfc hy'
      revert hy l
      apply by_cases_iSup ?_ m
      intro v V m hy l
      obtain ⟨m, e⟩ := Ultra.inf_mem.mp m
      exact V.up (le_iSup _ v) (edge_mem.mpr ⟨m, hy, (obj_eq.mpr e : obj V x = obj V (g i v)) ▸ l⟩)
    all_goals
      obtain ⟨hx, hy, a⟩ := edge_mem.mp a
      obtain ⟨hy', hz, b⟩ := edge_mem.mp b
    · exact edge_mem.mpr ⟨hx, hz, tr.transitive _ _ _ (firstNode_mem hx).1 (firstNode_mem hy).1
        (firstNode_mem hz).1 a b⟩
    · exact edge_mem.mpr ⟨hx, hy', (zfc.compare_preds tr (firstNode_mem hz).1 (firstNode_mem hz).2
        (firstNode_mem hx).1 (firstNode_mem hy').1 a b (firstNode_mem hx).2
        (firstNode_mem hy').2).1.mpr (lt.mpr l)⟩
    exact firstNode_injective hx hy' e ((zfc.compare_preds tr (firstNode_mem hz).1
      (firstNode_mem hz).2 (firstNode_mem hx).1 (firstNode_mem hy').1 a b (firstNode_mem hx).2
      (firstNode_mem hy').2).2 (by rw [e]))
  -- So the matrix t has a branch f.
  have m := Ultra.imp_mem.mp (U.up (iInf_le _ t) m) (U.up ht (hH.val_mem.mpr ⟨levels, tree⟩))
  clear levels
  revert tree
  refine by_cases_iSup (S := fun U ↦ IsTree Mem (obj U T) (obj U R) →
    ∃ b, IsCofinalBranch Mem (ordIn κ U o) (obj U T) (obj U R) b) (fun f V m tree ↦ ?_) m
    (.imp (isTree_hasValue _ _) (by has_value))
  have on {V : Ultra B} (m : branchVal t f ∈ V) := IsBranchOn.of_mem m
  have size : #(o.ToType × p.ToType) < κ :=
    prod_small k.large.le (mk_toType_lt ho) (mk_toType_lt hp)
  let g' (x : o.ToType × p.ToType) : Names κ B := g x.1 x.2
  refine (model_zfc κ V).exists_cofinalBranch (F := obj V (family g' f)) tree (fun x hx ↦ ?_)
    (fun x y hx hy ↦ ?_) fun a ha ↦ ?_
  · clear tree
    revert m
    apply forall_family size ?_ hx
    exact fun i V hi m ↦ (firstNode_mem ((on m).node i hi)).1
  -- Two nodes on different levels are comparable, and two nodes on one level are equal.
  · clear tree
    revert m y
    apply forall_family size ?_ hx
    intro i V hi m y hy
    revert hi m
    apply forall_family size ?_ hy
    intro j V hj hi m
    rcases lt_trichotomy i.1 j.1 with l | l | l
    · exact .inl (edge_mem.mp ((on m).link i j l hi hj)).2.2
    · exact .inr (.inl (by rw [(on m).unique i j l hi hj]))
    exact .inr (.inr (edge_mem.mp ((on m).link j i l hj hi)).2.2)
  -- f has nodes above every level.
  clear tree
  revert m
  apply forall_lt ho ?_ ha
  intro q hq V m
  have h := (on m).high (.mk ⟨q, hq⟩)
  revert m
  apply by_cases_iSup ?_ h
  intro x V h
  apply by_cases_iSup ?_ h
  intro l V h m
  exact ⟨_, _, mem_family size (f := g') x h, by simpa using lt.mpr l,
    (firstNode_mem ((on m).node x h)).2⟩

/-! ### The tree property

Let a < d be cardinals of V, and suppose that U contains the value `TreeProperty.reasonVal` for a
and d. If d is a regular cardinal in the model, then U contains the second part of this value. So
every ordinal below d has size at most a in the model, and the theorem applies to all trees of
height d.
-/

/-- Suppose that U contains the value `TreeProperty.reasonVal` for a and d, where a < d < κ. If d is
a regular cardinal in the model of U, then no tree of the model is a d-Aronszajn tree. -/
theorem not_isAronszajn {a d : Cardinal.{u}} (hd : d < κ) (ha : a < d) (m : reasonVal B a d ∈ U)
    (c : IsRegular Mem (ordIn κ U d.ord)) (T R : Model κ U) :
    ¬IsAronszajn Mem (ordIn κ U d.ord) T R := by
  rintro ⟨⟨tree, -, levels⟩, no⟩
  have l : d.ord < κ.ord := ord_lt_ord.mpr hd
  have la : a.ord < κ.ord := ord_lt_ord.mpr (ha.trans hd)
  rcases Ultra.sup_mem.mp m with m | m
  · exact rangeVal_notMem l c (ord_lt_ord.mpr ha) m
  obtain ⟨on, m⟩ := Ultra.inf_mem.mp m
  obtain ⟨T, rfl⟩ := obj_surjective T
  obtain ⟨R, rfl⟩ := obj_surjective R
  refine no (exists_branch la l T R (fun x hx ↦ ?_) m tree)
  -- The level x has size at most i for some i ∈ d. Locally i is an ordinal of V, and so it is an
  -- image of a.
  obtain ⟨v, hv, ⟨t, ht⟩, i, hi, inj⟩ := levels x hx
  refine ⟨⟨t, (hv t).mp ht⟩, ?_⟩
  have s : SizeAtMost Mem i (IsNodeAt T R U x) :=
    ((model_zfc κ U).sizeAtMost_of_injects inj).mono fun t ↦ (hv t).mpr
  clear hx tree m levels hv ht inj c no
  obtain ⟨x, rfl⟩ := obj_surjective x
  revert on s
  apply forall_lt l ?_ hi
  intro q hq V on s
  have on := V.up (iInf_le _ (.mk ⟨q, hq⟩)) on
  exact size_trans (P := fun U ↦ IsNodeAt T R U (obj U x)) la (hq.trans l) (by simpa using on) s

end TreeProperty.BV
