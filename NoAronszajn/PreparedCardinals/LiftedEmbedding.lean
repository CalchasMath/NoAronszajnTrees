module

public import NoAronszajn.MitchellForcing.PresentationsInTheGroundModel
public import NoAronszajn.PreparedCardinals.BranchLemma

/-!
# Lifting the embedding, and the way back

Let θ be the critical point of an elementary embedding. Suppose that θ has been prepared by a
forcing Φ, over a small partial ordering M, and that a Mitchell-type forcing R = M(β,τ,θ) is
performed beside Φ, over M as well. In this chapter we show that (τ,θ) has the two properties behind
a good pair in the extension: the tree property for systems, and coherent choices. This remains true
in the presence of further forcings. An M-name S may stand beside everything else, and a partial
ordering Q may come after the preparation. The difficulty is that Q need not be closed. It is
defined not only over M and Φ, but also over a Cohen part LC beside Φ, and all we know is that it
has lower bounds for requests which do not depend on LC. So the forcing in question is

    M ∗ (Φ × LC) ∗ (Q × R × S),

where R and S are defined over M. In this chapter it does not matter how the preparation is defined.
What we need to know is that an embedding lifts to the extension by M, Φ and Q, if the conditions of
Q are compared uniformly for all conditions of LC, and that Φ adds sufficiently many Cohen subsets.
For the preparation of PreparedCardinals/PreparationOfACardinal this will be verified in the next
chapter.

**The idea.** The names LC and S are presented by partial orderings K and Λ of the ground model, in
the sense of MitchellForcing/PresentationsInTheGroundModel. Let F be the forcing

    ((M ∗ (Φ × R)) × K × Λ) ∗ Q,

where the conditions of Q are compared uniformly for all conditions of LC. It projects to the
forcing in question, which we call P. The embedding lifts to V^F. For F is a product over the small
partial ordering M: one factor consists of Φ and Q, the other one of R, K and Λ. For the first
factor we have to add a *tail* L, which is defined over M, Φ and Q and is <θ-directed closed, and
some new Cohen conditions. For the second factor we have to add the residual forcing of R, which is
defined over M and the Cohen part of R and is <τ-directed closed, new Cohen conditions for the Cohen
part of R, and two partial orderings K' and Λ' for K and Λ. Apart from L and the residual forcing
everything which we add belongs to the ground model. Let F' be the forcing F together with all this.
The lifting exists in V^F', and there we find covers of systems by pieces of branches; see
MitchellForcing/LiftingEmbeddings.

It remains to come back from V^F' to V^P. For systems we need three steps.

* First we forget the residual forcing. This is the usual argument for Mitchell-type forcings, with
  a tree of height β and the Cohen subsets which are added by R.
* Then we pass from the uniform to the true comparison of Q, and at the same time we forget the tail
  L: in the true sense any two of its conditions are regarded as equivalent. Here it is the Cohen
  subsets added by Φ which choose between the labels. In this step the conditions of R are compared
  uniformly, too, so that they have restrictions to small sets of coordinates.
* Now we have a cover in the extension by M, Φ, Q and several partial orderings of the ground model:
  K, Λ, the forcing R in uniform comparison, and the partial orderings which have been added for the
  lifting. We come to P if we replace K, Λ and R by the names LC, S and R, and if we omit the last
  ones. No tree is needed for this step, because disagreements are early in the sense of
  Forcing/BranchLemmas (`early_of_presentation`). Q has a closed term forcing, and as θ is weakly
  compact, the products of the partial orderings of the ground model have the θ-chain condition,
  also if some of the factors are repeated.

The first two steps are applications of the branch lemma of PreparedCardinals/BranchLemma. During
these steps the partial orderings which have been added for the lifting are not forgotten. They have
the same properties as K and Λ, and so we regard them as parts of K and Λ.

For coherent choices the way back is shorter. A single argument on the square of the quotient leads
from V^F' to the forcing F in the true comparison, and from there coherent choices descend to V^P
like branches, since disagreements are early.

What do we need of the partial orderings M, K and Λ? In the first two steps all relations of a
system have to be treated at the same time, and for this we have to know that few possible answers
are left by M together with everything that stands beside it. So, as in
PreparedCardinals/FewAnswers, a set of levels is given, and at every level M has to be covered by
the product of a closed partial ordering and a Knaster one (`PreparedCardinal.BaseAt`). A partial
ordering like Λ is called a *companion* if it splits at every level, if it is θ-Knaster, and if its
conditions have restrictions (`PreparedCardinal.IsCompanion`). The partial ordering K has to be
closed instead (`PreparedCardinal.IsClosedBeside`).

## Main definitions

* `PreparedCardinal.Whole`: the forcing P.
* `PreparedCardinal.Base`, `PreparedCardinal.WithName`, `PreparedCardinal.extras`: the base of F,
  the forcing F, and the names which have to be added for the lifting.
* `PreparedCardinal.BaseAt`, `PreparedCardinal.IsCompanion`, `PreparedCardinal.IsClosedBeside`: what
  we need of M, Λ and K.

## Main results

* `early_of_presentation`, `Iterations.DisagreementsAreEarly.transfer`: disagreements are early, if
  a name is replaced by a partial ordering of the ground model which presents it.
* `PreparedCardinal.liftingOfParts`: the embedding lifts to V^F.
* `PreparedCardinal.principles_of_lifting`: the tree property for systems, and coherent choices.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty
open Posets Iterations LaterName

/-! ### Disagreements in a presentation

The last projection has a simple compatibility test. Two quotient conditions whose literal
coordinates in Λ are compatible have a common extension in the quotient. Thus we can apply
the same argument as for the linked pieces at a singular successor. Here the bound on the
levels comes from the chain condition on a product with two extra literal coordinates.
-/

section
variable {τ ξ : Cardinal.{u}} {A D Y Λ F F' P P' : Type u} [Preorder A] [Preorder Λ] [Preorder F]
    [Preorder F'] [Preorder P] [Preorder P'] {S : PosetName A Y}

/-- In the quotient of (A × Λ) ∗ Q over A ∗ S ∗ Q use the literal coordinate as colour.
Compatibility of colours suffices even when a factor of Λ is forgotten. -/
def literalColors (l : GroundPresentation S Λ) (Q : PosetName S.TwoStep D) :
    QuotientColoring (Q.mapFirst l.map) (fun a b : Λ ↦ ∃ z, z ≤ a ∧ z ≤ b) where
  paint _ x := x.1.2
  merge := by
    intro v t w x y wv wt vx ty fit
    have hx := ((Q.mapFirst l.map).mono wv).trans vx
    have hy := ((Q.mapFirst l.map).mono wt).trans ty
    obtain ⟨z, zx, zy, low, high⟩ := l.merge hx.1.2 hy.1.2 fit
    have below : S.condition w.1.1 (l.val z) ≤ l.map w.1 := ⟨le_rfl, low⟩
    exact ⟨((w.1.1, z), w.2), ⟨⟨hx.1.1, zx⟩, Q.mono below hx.2⟩,
      ⟨⟨hy.1.1, zy⟩, Q.mono below hy.2⟩, ⟨le_rfl, high⟩, Q.refl _ _⟩

/-- Bound the levels for a pair of literal colours. The three copies of Λ represent the
condition of the larger forcing and the two colours. -/
theorem early_of_presentation (l : GroundPresentation S Λ) (Q : PosetName S.TwoStep D)
    (cor : Q.CanCorrectNames) (cQ : IsLtClosed ξ Q.TermForcing) (reg : ξ.IsRegular) (td : τ ≤ ξ)
    (cc : ChainCondition ξ ((A × Λ) × Λ × Λ)) : DisagreementsAreEarly (Q.mapFirst l.map) τ ξ := by
  refine (literalColors l Q).early_of_bound fun J few u R ↦ ?_
  let G (q : Q.TermForcing) (s : (A × Λ) × Λ × Λ) (k : J) (i : Idx ξ) :=
    ∃ v : (Q.pull l.map).TwoStep, (Q.pull l.map).condition s.1 q.val ≤ v ∧ R v (k, s.2) i
  obtain ⟨q, hq, W, small, g⟩ := exists_few_values reg cc cQ (few.trans_le td) G
    (fun h ⟨v, e, a⟩ ↦ ⟨v, ⟨e.1, Q.trans (h _) e.2⟩, a⟩) ⟨u.2⟩
  obtain ⟨n, hn⟩ := exists_strict_bound reg small Subtype.val
  refine ⟨(u.1, q.val), ⟨le_rfl, hq _⟩, n, fun v hv k i a ↦ ?_⟩
  obtain ⟨d, dv, dq⟩ := cor _ _ _ hv.2
  obtain ⟨j, hj, s, ⟨t, e, b⟩, w, ws, wv⟩ :=
    g ⟨d⟩ dq (v.1, k.2) k.1 i ⟨v, ⟨le_rfl, dv⟩, a⟩
  exact ⟨(w.1, d), ⟨wv.1, Q.mono (l.map.mono wv.1) dv⟩, t,
    LE.le.trans (show (Q.pull l.map).condition w.1 d ≤ (Q.pull l.map).condition s.1 q.val
      from ⟨ws.1, dq _⟩) e, j, hn ⟨_, hj⟩, s.2.1, s.2.2,
    ⟨w.2.1, wv.2.1, ws.2.1⟩, ⟨w.2.2, wv.2.2, ws.2.2⟩, b⟩

/-- Let F' project to a dense subset of F. If disagreements are early for the projection from F' to
P, then also for the projection from F to P. Here P may be replaced by an isomorphic partial
ordering. -/
theorem _root_.TreeProperty.Iterations.DisagreementsAreEarly.transfer {ρ : Projection F' P'}
    (h : DisagreementsAreEarly ρ τ ξ) {ϕ : Projection F P} (ψ : Projection F' F)
    (on : ψ.HasDenseImage) (e : P' ≃o P) (comm : ∀ x, ϕ (ψ x) = e (ρ x)) :
    DisagreementsAreEarly ϕ τ ξ := by
  intro J few D keep u
  let im (v : PairsOver ρ) : PairsOver ϕ := ⟨(e v.1.1, ψ v.1.2.1, ψ v.1.2.2),
    (e.monotone v.2.1).trans_eq (comm _).symm, (e.monotone v.2.2).trans_eq (comm _).symm⟩
  have mono {v w : PairsOver ρ} (l : w ≤ v) : im w ≤ im v :=
    ⟨e.monotone l.1, ψ.mono l.2.1, ψ.mono l.2.2⟩
  obtain ⟨u', hu⟩ := on u
  obtain ⟨r, hr, n, g⟩ := h J few (fun v ↦ D (im v)) (fun l ↦ keep (mono l)) u'
  refine ⟨ψ r, (ψ.mono hr).trans hu, n, ?_⟩
  -- Every pair below (ψ(r),ψ(r)) has an extension which is the image of a pair below (r,r).
  rintro ⟨⟨p, s, t⟩, ps, pt⟩ h₁ h₂ x i hD
  obtain ⟨s₁, hs, l₁⟩ := ϕ.lift s p ps
  obtain ⟨s', sr, l₂⟩ := ψ.lift r s₁ (hs.trans h₁)
  have l₃ := (ϕ.mono l₂).trans l₁
  obtain ⟨t₁, ht, l₄⟩ := ϕ.lift t _ (l₃.trans pt)
  obtain ⟨t', tr, l₅⟩ := ψ.lift r t₁ (ht.trans h₂)
  have l₆ := (ϕ.mono l₅).trans l₄
  let v : PairsOver ρ := ⟨(ρ t', s', t'), e.le_iff_le.mp (by rwa [← comm, ← comm]), le_rfl⟩
  have low : im v ≤ ⟨(p, s, t), ps, pt⟩ :=
    ⟨(comm _).symm.trans_le (l₆.trans l₃), l₂.trans hs, l₅.trans ht⟩
  obtain ⟨w, hw, j, hj, k⟩ := g v sr tr x i (keep low hD)
  exact ⟨im w, (mono hw).trans low, j, hj, k⟩

end

namespace PreparedCardinal
open BranchLemmas BinaryTree CohenByNames PartialFunctions
open BV (closed_of_directed)

/-! ### The lifting

The forcing F is the iteration of a base and Q. The base consists of M with Φ and R, and of two
partial orderings K and Λ of the ground model. We show that the embedding lifts to V^F, if it lifts
to the extensions by M, Φ and Q, by the Cohen part of R, by K, and by Λ. In the last three cases the
lifting exists after forcing with a partial ordering of the ground model.
-/

section
variable {β τ θ : Cardinal.{u}} {M V E₀ D Lab Z₀ K Λ K' Λ' N₁ A₁ : Type u} [Preorder M]
    [Preorder V] [Preorder K] [Preorder Λ] [Preorder K'] [Preorder Λ'] [Preorder N₁] [Preorder A₁]
    {π : Projection M V} (r : MitchellParameters π β τ θ) (Φ : PosetName M E₀)

/-- The base: M with Φ and with the forcing R = M(β,τ,θ), beside two partial orderings K and Λ of
the ground model. -/
abbrev Base (K Λ : Type u) := (r.forcing.pull Φ.fst).TwoStep × (K × Λ)

/-- The projection of the base to the part which consists of M, Φ and K. -/
def seeBase (K Λ : Type u) [Preorder K] [Preorder Λ] :
    Projection (Base r Φ K Λ) (Φ.TwoStep × K) where
  toFun x := (x.1.1, x.2.1)
  mono _ _ h := ⟨h.1.1, h.2.1⟩
  lift x y h := ⟨((y.1, x.1.2), (y.2, x.2.2)), ⟨⟨h.1, PosetName.refl _ _ _⟩, h.2, le_rfl⟩, le_rfl⟩

/-- The projection of the base to the Cohen part of R. -/
def seeCohen (K Λ : Type u) [Preorder K] [Preorder Λ] :
    Projection (Base r Φ K Λ) r.cohen.TwoStep where
  toFun x := (x.1.1.1, x.1.2.1)
  mono _ _ h := ⟨h.1.1.1, h.1.2.1⟩
  lift x y h := ⟨(((y.1, x.1.1.2), (y.2, x.1.2.2)), x.2),
    ⟨⟨⟨h.1, Φ.refl _ _⟩, h.2, PosetName.refl _ _ _⟩, le_rfl⟩, le_rfl⟩

variable {Φ} (Q : PosetName Φ.TwoStep D) (L : PosetName Q.TwoStep Lab) {U : Measure θ Z₀}
    {pt : Z₀ → Idx θ} (pts : IsNormalFineFor U fun z ↦ Iio (pt z))

/-- The forcing F: the base, followed by a name Q over M and Φ. -/
abbrev WithName (K Λ : Type u) [Preorder K] [Preorder Λ] :=
  (Q.pull ((seeBase r Φ K Λ).comp (.fst _ _))).TwoStep

/-- The names which have to be added for the lifting: the tail L and the residual forcing of R. -/
abbrev extras (K Λ : Type u) [Preorder K] [Preorder Λ] :
    PosetName (WithName r Q K Λ) (Lab × ∀ z, r.LatePart (pt z)) :=
  (L.pull (Q.mapFirst _)).prodName
    ((r.residual pts).pull ((PosetName.fst _).comp (seeCohen r Φ K Λ)))

/-- The embedding lifts to V^F. The forcing F is a product over M, where one factor consists of Φ
and Q, and the other one of R, K and Λ. The lifting exists after forcing with the tail L, with the
residual forcing, and with the partial orderings K', Λ', N₁ and A₁ which belong to K, to Λ, to Φ,
and to the Cohen part of R. -/
def liftingOfParts (few : #M < θ)
    (late : EmbeddingLifts U ((Projection.fst L.TwoStep N₁).comp L.fst))
    (row : LiftsWithFactor U r.cohen.TwoStep A₁) (col : LiftsWithFactor U K K')
    (side : LiftsWithFactor U Λ Λ') :
    EmbeddingLifts U ((extras r Q L pts K Λ).prodName (.ofGround _ (K' × (Λ' × (N₁ × A₁))))).fst :=
  late.productOver few ((r.lifting pts row).prod (col.prod side)) (Q.fst.comp Φ.fst)
    ((Projection.fst _ _).comp (r.second.fst.comp r.cohen.fst)) (F := WithName r Q K Λ)
    (F' := ((extras r Q L pts K Λ).prodName (.ofGround _ (K' × (Λ' × (N₁ × A₁))))).TwoStep)
    (a := fun x ↦ (x.1.1.1, x.2)) (b := fun x ↦ (((x.1.1.1.1, x.1.1.2.1), x.1.1.2.2), x.1.2))
    (a' := fun x ↦ (((x.1.1.1.1, x.1.2), x.2.1.1), x.2.2.2.2.1))
    (b' := fun x ↦ ((((x.1.1.1.1.1, x.1.1.1.2.1), (x.1.1.1.2.2, x.2.1.2)), x.2.2.2.2.2),
      (x.1.1.2, (x.2.2.1, x.2.2.2.1))))
    { le_iff := ⟨fun h ↦ ⟨⟨h.1.1.1, h.2⟩, ⟨⟨h.1.1.1.1, h.1.1.2.1⟩, h.1.1.2.2⟩, h.1.2⟩,
        fun h ↦ ⟨⟨⟨h.1.1, h.2.1.1.2, h.2.1.2⟩, h.2.2⟩, h.1.2⟩⟩
      glue := fun x y c h k ↦ ⟨((((c, x.1.2), (y.1.1.2, y.1.2)), y.2), x.2),
        ⟨⟨h, Φ.refl _ _⟩, Q.refl _ _⟩, ⟨⟨k, r.cohen.refl _ _⟩, r.second.refl _ _⟩, le_rfl⟩ }
    { le_iff := ⟨fun h ↦ ⟨⟨⟨⟨h.1.1.1.1, h.1.2⟩, h.2.1.1⟩, h.2.2.2.2.1⟩,
          ⟨⟨⟨h.1.1.1.1.1, h.1.1.1.2.1⟩, h.1.1.1.2.2, h.2.1.2⟩, h.2.2.2.2.2⟩, h.1.1.2, h.2.2.1,
          h.2.2.2.1⟩,
        fun h ↦ ⟨⟨⟨⟨h.1.1.1.1, h.2.1.1.1.2, h.2.1.1.2.1⟩, h.2.2.1⟩, h.1.1.1.2⟩,
          ⟨h.1.1.2, h.2.1.1.2.2⟩, h.2.2.2.1, h.2.2.2.2, h.1.2, h.2.1.2⟩⟩
      glue := fun x y c h k ↦ ⟨(((((c, x.1.1.1.2), (y.1.1.1.2, y.1.1.2.1)), y.2.1), x.1.1.2),
          ((x.1.2, y.1.1.2.2), (y.2.2.1, (y.2.2.2, (x.2, y.1.2))))),
        ⟨⟨⟨⟨h, Φ.refl _ _⟩, Q.refl _ _⟩, L.refl _ _⟩, le_rfl⟩, ⟨⟨⟨k, r.cohen.refl _ _⟩,
          r.second.refl _ _, (r.residual pts).refl _ _⟩, le_rfl⟩, le_rfl⟩ }
    (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

end

/-! ### The cover of the base, and the way to the whole forcing

Now we look at the projection from F to the forcing P in which we are interested. We also introduce
the *uniform base*, in which the conditions of R are compared uniformly, that is, as functions of
the ground model. It is a product of partial orderings, and it projects to the base.
-/

/-- A cover of B' is also a cover of B, if B' projects to B and sees the same condition of C. -/
def CoverOfBase.down {B B' C U J L : Type u} [Preorder B] [Preorder B'] [Preorder C] [Preorder U]
    [Preorder J] [Preorder L] {τ : Cardinal.{u}} {σ : Projection C U} {see : Projection B C}
    {e : Projection B' B} (D : CoverOfBase σ (e.comp see) τ J L) (on : e.HasDenseImage) :
    CoverOfBase σ see τ J L :=
  { D with map := D.map.comp e, onto := D.onto.comp on }

section
variable {β τ θ : Cardinal.{u}} {M V E₀ Y₀ Y D K Λ : Type u} [Preorder M] [OrderTop M]
    [Preorder V] [Preorder K] [Preorder Λ] {π : Projection M V} (r : MitchellParameters π β τ θ)
    {Φ : PosetName M E₀} {LC : PosetName M Y₀} {S : PosetName M Y}

/-- The product of M ∗ Φ with K and with a partial ordering W is covered by the product of two
partial orderings in the sense of `CoverOfBase`. The first factor consists of the term forcing for Φ
and of K, and the second one of M and W. -/
def coverOfBase {W : Type u} [Preorder W] (cor : Φ.CanCorrectNames)
    (cΦ : IsLtClosed τ Φ.TermForcing) (cK : IsLtClosed τ K) (few : LeavesFewAnswers τ (M × W)) :
    CoverOfBase (.fst Φ.TwoStep K) (.fst (Φ.TwoStep × K) W) τ (Φ.TermForcing × K) (M × W) where
  map := {
    toFun v := (((v.2.1, v.1.1.val), v.1.2), v.2.2)
    mono _ _ l := ⟨⟨⟨l.2.1, l.1.1 _⟩, l.1.2⟩, l.2.2⟩
    lift := by
      rintro ⟨⟨φ, k⟩, m, w⟩ ⟨⟨⟨m', φ'⟩, k'⟩, w'⟩ ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      obtain ⟨φ₁, a, b⟩ := cor _ _ _ h₂
      exact ⟨((⟨φ₁⟩, k'), (m', w')), ⟨⟨b, h₃⟩, h₁, h₄⟩, ⟨⟨le_rfl, a⟩, le_rfl⟩, le_rfl⟩ }
  onto := fun ⟨⟨⟨m, φ⟩, k⟩, w⟩ ↦ ⟨((⟨φ⟩, k), (m, w)), le_rfl⟩
  closed := closed_prod cΦ cK
  few := few
  top v := ((⊤, v.1.val), v.2)
  top_mono _ _ l := ⟨⟨le_rfl, l.1 _⟩, l.2⟩
  le_top _ := ⟨⟨le_top, Φ.refl _ _⟩, le_rfl⟩
  greatest h k := ⟨k, h.2⟩

omit [OrderTop M] in
variable (Φ) in
/-- The projection from the uniform base to the base. -/
abbrev uniformBase (K Λ : Type u) [Preorder K] [Preorder Λ] :
    Projection ((Φ.TwoStep × K) × (r.UniformCondition × Λ)) (Base r Φ K Λ) :=
  (projectionOfIso (regroup _ _ _ _)).comp ((r.presentation.pull Φ.fst).map.prod (.refl (K × Λ)))

omit [OrderTop M] in
/-- Its image is dense. -/
theorem uniformBase_onto : (uniformBase r Φ K Λ).HasDenseImage :=
  (iso_onto _).comp (dense_image_prod (r.presentation.pull Φ.fst).map_onto fun x ↦ ⟨x, le_rfl⟩)

omit [OrderTop M]
variable (Q : PosetName (Φ.prodName LC).TwoStep D) (l₁ : GroundPresentation LC K)
    (l₂ : GroundPresentation S Λ)

variable (Φ) in
/-- The projection from M, Φ and K to M, Φ and LC, over which Q is defined. -/
def seeNames : Projection (Φ.TwoStep × K) (Φ.prodName LC).TwoStep where
  toFun x := (x.1.1, (x.1.2, l₁.val x.2))
  mono _ _ h := ⟨h.1.1, h.1.2, l₁.mono h.2 _⟩
  lift := by
    rintro ⟨⟨m, φ⟩, k⟩ ⟨m', φ', y⟩ ⟨h₁, h₂, h₃⟩
    obtain ⟨k', a, b⟩ := l₁.lift h₃
    exact ⟨((m', φ'), k'), ⟨⟨h₁, h₂⟩, a⟩, le_rfl, Φ.refl _ _, b⟩

/-- Its image is dense. -/
theorem seeNames_onto : (seeNames Φ l₁).HasDenseImage := fun ⟨m, φ, y⟩ ↦
  let ⟨k, hk⟩ := l₁.on m y; ⟨((m, φ), k), le_rfl, Φ.refl _ _, hk⟩

variable (S) in
/-- The whole forcing P: M with Φ and LC, followed by Q, R and S, which stand beside each other. -/
abbrev Whole := (Q.prodName ((r.forcing.prodName S).pull (Φ.prodName LC).fst)).TwoStep

/-- The projection from the base with Q to the whole forcing. -/
def toWhole :
    Projection ((Q.pull (seeNames Φ l₁)).pull (seeBase r Φ K Λ)).TwoStep (Whole r S Q) where
  toFun x := ((x.1.1.1.1, (x.1.1.1.2, l₁.val x.1.2.1)), (x.2, (x.1.1.2, l₂.val x.1.2.2)))
  mono _ _ h := ⟨⟨h.1.1.1.1, h.1.1.1.2, l₁.mono h.1.2.1 _⟩, h.2, h.1.1.2, l₂.mono h.1.2.2 _⟩
  lift := by
    rintro ⟨⟨⟨⟨m, φ⟩, ρ⟩, k, l⟩, q⟩ ⟨⟨m', φ', y⟩, q', ρ', s⟩ ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩
    obtain ⟨k', a, a'⟩ := l₁.lift h₃
    obtain ⟨l', b, b'⟩ := l₂.lift h₆
    have e : (Φ.prodName LC).condition m' (φ', l₁.val k') ≤ (m', (φ', y)) :=
      ⟨le_rfl, Φ.refl _ _, a'⟩
    exact ⟨((((m', φ'), ρ'), (k', l')), q'), ⟨⟨⟨⟨h₁, h₂⟩, h₅⟩, a, b⟩, Q.mono e h₄⟩,
      e, Q.refl _ _, r.forcing.refl _ _, b'⟩

/-- Its image is dense. -/
theorem toWhole_onto : (toWhole r Q l₁ l₂).HasDenseImage := by
  rintro ⟨⟨m, φ, y⟩, q, ρ, s⟩
  obtain ⟨k, a⟩ := l₁.on m y
  obtain ⟨l, b⟩ := l₂.on m s
  exact ⟨((((m, φ), ρ), (k, l)), q), ⟨le_rfl, Φ.refl _ _, a⟩, Q.refl _ _, r.forcing.refl _ _, b⟩

/-- Disagreements are early for this projection, if we start with the uniform base. Here θ is weakly
compact, the term forcing for Q is <θ-closed, and M ∗ Φ and all partial orderings of the ground
model have the θ-chain condition. -/
theorem early_toWhole (t : IsWeaklyCompact θ) (cor : Q.CanCorrectNames)
    (cQ : IsLtClosed θ Q.TermForcing) (cc : ChainCondition θ Φ.TwoStep)
    (cK : ChainCondition θ K) (cR : ChainCondition θ r.UniformCondition)
    (cΛ : ChainCondition θ Λ) (o : r.Condition × Y) : DisagreementsAreEarly
      ((((Q.pull (seeNames Φ l₁)).pull (seeBase r Φ K Λ)).mapFirst (uniformBase r Φ K Λ)).comp
        (toWhole r Q l₁ l₂)) τ θ := by
  let l := (l₁.both (r.presentation.both l₂)).pull Φ.fst
  let see : Projection ((LC.prodName (r.forcing.prodName S)).pull Φ.fst).TwoStep
      (Φ.prodName LC).TwoStep := {
    toFun x := (x.1.1, (x.1.2, x.2.1))
    mono _ _ h := ⟨h.1.1, h.1.2, h.2.1⟩
    lift x y h := ⟨((y.1, y.2.1), (y.2.2, x.2.2)), ⟨⟨h.1, h.2.1⟩, h.2.2, PosetName.refl _ _ _⟩,
      le_rfl⟩ }
  let e : (Q.pull see).TwoStep ≃o Whole r S Q := {
    toFun x := ((x.1.1.1, (x.1.1.2, x.1.2.1)), (x.2, x.1.2.2))
    invFun x := (((x.1.1, x.1.2.1), (x.1.2.2, x.2.2)), x.2.1)
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := ⟨fun h ↦ ⟨⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2, h.2.2⟩, h.2.1⟩,
      fun h ↦ ⟨⟨h.1.1.1, h.1.1.2, h.1.2.1⟩, h.2, h.1.2.2⟩⟩ }
  have cO := t.prod cK (t.prod cR cΛ)
  let whole := ((Q.pull (seeNames Φ l₁)).pull (seeBase r Φ K Λ)).pull (uniformBase r Φ K Λ)
  exact (early_of_presentation l (Q.pull see) (cor.pull see)
    (PosetName.terms_pull_closed cQ fun x ↦ ⟨((x.1, x.2.1), (x.2.2, o)), le_rfl⟩) t.1.isRegular
    r.below.le (t.prod (t.prod cc cO) (t.prod cO cO))).transfer
      (whole.mapFirst (projectionOfIso (OrderIso.prodAssoc _ _ _).symm))
        (PosetName.mapFirst_onto _ (iso_onto _)) e fun _ ↦ rfl

end

/-! ### What we need of the partial orderings

Let a set of levels for τ be given, as in PreparedCardinals/FewAnswers. At every level b the partial
ordering M, together with everything that stands beside it, has to be covered by the product of a
<b-closed partial ordering and one with the b-chain condition. We formulate this separately for M
and for the partial orderings which stand beside it. At the end of the section we show that the
forcing R, in uniform comparison, satisfies the second condition.
-/

/-- What we need of the base M of a forcing M(β,τ,θ) at a cardinal b > β, where the Cohen conditions
are named over V: V has fewer than b elements, and M is covered by the product of a <b-closed
partial ordering and a b-Knaster one. -/
structure BaseAt (M V : Type u) [Preorder M] (β b : Cardinal.{u}) : Prop where
  wide : β < b
  few : #V < b
  cover : ∃ (Y L : Type u) (_ : Preorder Y) (_ : Preorder L) (g : Projection (Y × L) M),
    g.HasDenseImage ∧ IsLtClosed b Y ∧ IsKnasterAt b L

/-- If S splits at an inaccessible cardinal b, then the product of the base with S factors at b. -/
theorem BaseAt.factors {b β : Cardinal.{u}} {M V S : Type u} [Preorder M] [Preorder S]
    (R : BaseAt M V β b) (high : b.IsInaccessible) (h : SplitsAt b S) :
    FactorsUpToProjection b (M × S) PUnit.{u+1} := by
  obtain ⟨Y, L₁, _, _, g, on, clY, k₁⟩ := R.cover
  obtain ⟨H, L, _, _, clH, k, ⟨i⟩⟩ := h
  exact (FactorsUpToProjection.of_prod high.isRegular (closed_prod clY clH)
    ((k₁.prod k high.aleph0_lt.le).cc high)).down
      ((projectionOfIso (regroup Y H L₁ L)).comp (g.prod (projectionOfIso i)))
        ((iso_onto _).comp (dense_image_prod on (iso_onto i)))

/-- What we need of a partial ordering K of the ground model which presents a Cohen part beside the
preparation Φ: it is <χ-closed and θ-Knaster. The later forcing Q may be defined over such a Cohen
part. -/
def IsClosedBeside (χ θ : Cardinal.{u}) (K : Type u) [Preorder K] : Prop :=
  Nonempty K ∧ IsLtClosed χ K ∧ IsKnasterAt θ K

section
variable {τ θ κ : Cardinal.{u}} {S S' : Type u} [Preorder S] [Preorder S']

/-- What we need of a partial ordering S of the ground model which stands beside the forcing
M(β,τ,θ): it splits at every level b, that is, it is the product of a <b-closed partial ordering and
a b-Knaster one; it is θ-Knaster; and its conditions have restrictions to small sets of coordinates.
Here 𝔟 is a set of levels for τ, and κ is the bound for the supports. -/
structure IsCompanion (𝔟 : Levels τ) (κ θ : Cardinal.{u}) (S : Type u) [Preorder S] : Prop where
  high : θ.IsInaccessible
  reg : κ.IsRegular
  lt : κ < θ
  point : Nonempty S
  splits : ∀ b ∈ 𝔟.set, SplitsAt b S
  thin : IsKnasterAt θ S
  /-- The conditions of S have restrictions to small sets of coordinates. -/
  words : Nonempty (Restrictions S θ κ)

namespace IsCompanion
variable {𝔟 : Levels τ}

/-- In particular S has the θ-chain condition. -/
theorem cc (h : IsCompanion 𝔟 κ θ S) : ChainCondition θ S := h.thin.cc h.high

/-- The product of two such partial orderings. -/
theorem prod (h : IsCompanion 𝔟 κ θ S) (h' : IsCompanion 𝔟 κ θ S') :
    IsCompanion 𝔟 κ θ (S × S') where
  high := h.high
  reg := h.reg
  lt := h.lt
  point := have _ := h.point; have _ := h'.point; inferInstance
  splits b hb := (h.splits b hb).prod (h'.splits b hb) (𝔟.high b hb).aleph0_lt.le
  thin := h.thin.prod h'.thin h.high.aleph0_lt.le
  words := let ⟨w⟩ := h.words; let ⟨w'⟩ := h'.words; ⟨w.prod w' h.reg.aleph0_le h.lt.le⟩

/-- The conditions of M(β,τ,θ), compared uniformly. At every level b we have β < b ≤ τ, and so the
Cohen part is b-Knaster, and the second coordinate is <b-closed. -/
theorem uniform {β : Cardinal.{u}} {M V : Type u} [Preorder M] [Preorder V] {π : Projection M V}
    (r : MitchellParameters π β τ θ) (reg : κ.IsRegular) (lt : κ < θ) (le : τ ≤ κ)
    (h : ∀ b ∈ 𝔟.set, BaseAt M V β b) : IsCompanion 𝔟 κ θ r.UniformCondition where
  high := r.fits.high
  reg := reg
  lt := lt
  point := ⟨r.largest⟩
  splits b hb :=
    have inf := (𝔟.high b hb).aleph0_lt.le
    (SplitsAt.of_knaster (fn_knaster r.fits.reg.aleph0_le (h b hb).wide
      (letters (𝔟.high b hb).isStrongLimit (h b hb).few) _)).prod
        (.closed inf (r.second_isLtClosed.mono (𝔟.le b hb))) inf
  thin := r.uniform_isKnasterAt
  words := ⟨((Restrictions.ofSupports r.fits.high r.fits.reg.aleph0_le fun _ ↦
    r.fits.letters).grows (r.lt.le.trans le)).prod ((Restrictions.ofSupports r.fits.high
      r.low.aleph0_le fun j : Idx θ × Idx τ ↦ r.card_value_lt j.1).grows le) reg.aleph0_le lt.le⟩

end IsCompanion

end

/-! ### The two principles

Now we follow the plan of the introduction. For the preparation Φ we assume that M ∗ Φ is covered by
the product of a <χ-closed partial ordering H and a partial ordering L' with the χ-chain condition,
where the coordinate in L' can be read off from a condition of M ∗ Φ, and that it adds θ many
binary sequences of a regular length κ with τ ≤ κ < χ.
-/

section
variable {β τ θ κ χ : Cardinal.{u}} {M V E₀ Y₀ Y D Lab Z₀ K K' Λ E H L' A : Type u} [Preorder M]
    [OrderTop M] [Preorder V] [Preorder K] [Preorder K'] [Preorder Λ] [Preorder E] [Preorder H]
    [Preorder L'] {π : Projection M V} (r : MitchellParameters π β τ θ) {Φ : PosetName M E₀}
    {LC : PosetName M Y₀} {S : PosetName M Y} (Q : PosetName (Φ.prodName LC).TwoStep D)
    [OrderTop (Φ.prodName LC).TwoStep] [Nonempty D] (l₁ : GroundPresentation LC K)
    (l₂ : GroundPresentation S Λ) {U : Measure θ Z₀} {pt : Z₀ → Idx θ}
    (pts : IsNormalFineFor U fun z ↦ Iio (pt z))
    (L : PosetName (uniformAlong Q (Φ.forget LC)).TwoStep Lab)

include l₁ l₂ in
/-- The tree property for systems and coherent choices hold at (τ,θ) in the extension by the forcing
P = M ∗ (Φ × LC) ∗ (Q × R × S), under the following hypotheses. The cardinal θ is weakly compact.
The preparation Φ is forced to be <τ-directed closed, has the θ-chain condition together with M, and
is covered as we have just described. The names LC and S are presented by K and Λ, where K is as in
`IsClosedBeside`, and Λ is a companion. The base M satisfies `BaseAt` at every level. The name Q has
lower bounds for fewer than θ requests which do not depend on LC. Finally, the embedding lifts to
V^F after forcing with a tail L which is <θ-directed closed, with the residual forcing of R, and
with partial orderings K' and E of the ground model which have the same properties as K and Λ. -/
theorem principles_of_lifting {𝔟 : Levels τ} (t : IsWeaklyCompact θ) (τκ : τ ≤ κ) (κχ : κ < χ)
    (regχ : χ.IsRegular) (χθ : χ ≤ θ) (cΦ : Φ.IsDirectedClosed τ) (ccΦ : ChainCondition θ Φ.TwoStep)
    (cover : CoveredIteration H L' Φ.TwoStep) (clH : IsLtClosed χ H) (ccL : ChainCondition χ L')
    {val : A → ElementName Φ.TwoStep Pigeonhole.Bit.{u}} (strings : BinarySequences val (Idx κ) θ)
    (count : #(Address (Idx κ) A) < χ) (hK : IsClosedBeside χ θ K) (hK' : IsClosedBeside χ θ K')
    (hΛ : IsCompanion 𝔟 κ θ Λ) (hE : IsCompanion 𝔟 κ θ E) (base : ∀ b ∈ 𝔟.set, BaseAt M V β b)
    (bounds : HasLowerBounds θ (Φ.forget LC) Q) (cL : L.IsDirectedClosed θ) (lab₀ : Lab)
    (G : EmbeddingLifts U ((extras r _ L pts K Λ).prodName (.ofGround _ (K' × E))).fst) :
    TreePropertyForSystems (Whole r S Q) τ θ ∧ CoherentChoicesAt (Whole r S Q) τ θ := by
  have high := r.fits.high
  have reg := high.isRegular
  have inf := reg.aleph0_le
  have infτ := r.low.aleph0_le
  have lt := r.below.le
  have τχ := τκ.trans κχ.le
  have hR : IsCompanion 𝔟 κ θ r.UniformCondition := .uniform r hΛ.reg hΛ.lt τκ base
  have ⟨_, cK, tK⟩ := hK
  have ⟨_, cK', tK'⟩ := hK'
  have _ := hΛ.point
  have _ := hE.point
  let ρ₀ : r.Condition := (r.largestCohen, r.largestSecond)
  let o : K × Λ := Classical.arbitrary _
  have cU := r.residual_directedClosed pts
  -- The conditions of Q are compared uniformly for all conditions of LC, and truly. We can start
  -- with any partial orderings K₂ and Λ₂ which present LC and S.
  have h₀ := UniformComparison.of_hasLowerBounds inf bounds
  have cQ : IsLtClosed θ Q.TermForcing := closed_of_directed bounds.termForcing_directedClosed
  have cX {K₂ : Type u} [Preorder K₂] (l : GroundPresentation LC K₂) :=
    PosetName.terms_pull_closed cQ (seeNames_onto (Φ := Φ) l)
  have early {K₂ Λ₂ : Type u} [Preorder K₂] [Preorder Λ₂] (k₁ : GroundPresentation LC K₂)
      (k₂ : GroundPresentation S Λ₂) (cc₁ : IsKnasterAt θ K₂) (cc₂ : IsCompanion 𝔟 κ θ Λ₂) :=
    early_toWhole r Q k₁ k₂ t h₀.canCorrectNames cQ ccΦ (cc₁.cc high) hR.cc cc₂.cc (ρ₀, l₂.val o.2)
  have factors {S : Type u} [Preorder S] (h : ∀ b ∈ 𝔟.set, SplitsAt b S) (b) (hb : b ∈ 𝔟.set) :=
    (base b hb).factors (𝔟.high b hb) (h b hb)
  let cov {K₂ W : Type u} [Preorder K₂] [Preorder W] (cK : IsLtClosed χ K₂)
      (h : IsCompanion 𝔟 κ θ W) := coverOfBase (K := K₂) (W := W) (cΦ.refines infτ)
    (closed_of_directed cΦ.fixed) (cK.mono τχ) (𝔟.leavesFewAnswers (factors h.splits))
  constructor
  · -- First we show the tree property for systems. The partial orderings which are added for the
    -- lifting are regarded as parts of the base. Then W stands beside M, the preparation and LC.
    let W := r.UniformCondition × (Λ × E)
    have hW : IsCompanion 𝔟 κ θ W := hR.prod (hΛ.prod hE)
    have tK₂ := tK.prod tK' inf
    have cK₂ := closed_prod cK cK'
    have ccB : ChainCondition θ ((Φ.TwoStep × (K × K')) × W) :=
      t.prod (t.prod ccΦ (tK₂.cc high)) hW.cc
    -- The names Q and L are compared uniformly. In the true sense any two conditions of L are
    -- regarded as equivalent.
    let g := seeNames Φ (l₁.beside K')
    let T := twoStep (uniformAlong Q (Φ.forget LC)) L
    let X := (Q.pull g).prodName (.allEquivalent _ Lab)
    have h : UniformComparison (.fst Φ.TwoStep (K × K')) T X θ := (h₀.pull g).after cL
    have cT : IsLtClosed θ T.TermForcing := closed_of_directed h.closed.fixed
    let see := seeBase r Φ (K × K') (Λ × E)
    let υ := uniformBase r Φ (K × K') (Λ × E)
    have onυ := uniformBase_onto r (Φ := Φ) (K := K × K') (Λ := Λ × E)
    let D₁ : CoverOfBase (.fst Φ.TwoStep (K × K')) see τ _ _ :=
      CoverOfBase.down (e := υ) (cov cK₂ hW) onυ
    -- The forcing F₂ is the base with T, and it projects to the whole forcing.
    let F₂ := WithName r T (K × K') (Λ × E)
    let R₂ := coveredByTerms T (h.closed.refines inf) (see.comp (.fst Φ.TwoStep (K × K')))
    let toWhole₂ := (((Q.pull g).pull see).forget (.allEquivalent _ Lab)).comp
      (toWhole r Q (l₁.beside K') (l₂.beside E))
    let true₂ := (h.pull see).toTrue.comp toWhole₂
    let toC : Projection F₂ r.cohen.TwoStep := (PosetName.fst _).comp (seeCohen r Φ _ _)
    let e₁ : ((r.residual pts).pull toC).TwoStep ≃o
        ((extras r _ L pts K Λ).prodName (.ofGround _ (K' × E))).TwoStep := {
      toFun x := (((x.1.1.1, (x.1.1.2.1.1, x.1.1.2.2.1)), x.1.2.1),
        ((x.1.2.2, x.2), (x.1.1.2.1.2, x.1.1.2.2.2)))
      invFun y := (((y.1.1.1, ((y.1.1.2.1, y.2.2.1), (y.1.1.2.2, y.2.2.2))), (y.1.2, y.2.1.1)),
        y.2.1.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := ⟨fun h ↦ ⟨⟨⟨h.1.1.1, ⟨h.1.1.2.1, h.2.2.1⟩, h.1.1.2.2, h.2.2.2⟩, h.1.2,
          h.2.1.1⟩, h.2.1.2⟩,
        fun h ↦ ⟨⟨⟨h.1.1.1, h.1.1.2.1.1, h.1.1.2.2.1⟩, h.1.2.1⟩, ⟨h.1.2.2, h.2⟩, h.1.1.2.1.2,
          h.1.1.2.2.2⟩⟩ }
    refine G.treeProperty (((h₀.pull (seeNames Φ l₁)).pull (seeBase r Φ K Λ)).toTrue.comp
      (toWhole r Q l₁ l₂)) pts.fine (fun y ↦ let ⟨x, hx⟩ := toWhole_onto r Q l₁ l₂ y
        ⟨(x, ((lab₀, fun z ↦ SmallSupport.empty τ r.low.pos _), Classical.arbitrary _)), hx⟩)
          inf r.below fun J fewJ T' u n P ↦ ?_
    -- The first use of the branch lemma. We forget the residual forcing.
    let _ : OrderTop r.cohen.TwoStep := {
      top := (⊤, r.largestCohen)
      le_top := fun _ ↦ ⟨le_top, r.cohen_top _ _⟩ }
    obtain ⟨a, ha⟩ := 𝔟.nonempty
    have few₀ := card_address_lt (𝔟.high a ha) (base a ha).wide
      (letters (𝔟.high a ha).isStrongLimit (base a ha).few)
    have fewV : #(Idx τ) < θ := (mk_ord_toType _).trans_lt r.below
    obtain ⟨str⟩ := exists_binarySequences (Projection.refl r.cohen.TwoStep) r.fits.reg r.fits.lt
    obtain ⟨p₁, h₁, m₁, ⟨P₁⟩⟩ := exists_covers_of_fst (σ := toC) infτ cU
      (((projectionOfIso (OrderIso.prodAssoc _ _ _)).comp
        ((Projection.refl T.TermForcing).prod D₁.map)).comp R₂.onto)
      (((iso_onto _).comp (dense_image_prod (fun x ↦ ⟨x, le_rfl⟩) D₁.onto)).comp R₂.dense)
      (closed_prod (cT.mono lt) D₁.closed) D₁.few lt str r.fits.reg (base a ha).wide
      (factors hW.splits a ha) few₀ (𝔟.le a ha)
      ((FactorsUpToProjection.of_prod reg cT (onυ.cc ccB)).down R₂.onto R₂.dense) fewJ fewV
      (T := fun j ↦ true₂.pull (T'.incompatibleNodes j))
      (P.along (projectionOfIso e₁) (e₁.apply_symm_apply u).le)
    have few₁ := prod_small infτ (few₀.trans_le (𝔟.le a ha)) fewJ
    -- We read these covers over the uniform base. The second use of the branch lemma leads from the
    -- uniform to the true comparison.
    let υT := (T.pull (see.comp (.fst Φ.TwoStep (K × K')))).mapFirst υ
    let true₃ := ((X.pull see).mapFirst υ).comp toWhole₂
    obtain ⟨c₁, hc₁⟩ := onυ p₁.1
    obtain ⟨p₂, h₂, m₂, ⟨P₂⟩⟩ := exists_covers_of_uniform h reg (cov cK₂ hW) lt
      (PosetName.terms_prod_closed (cX _) PosetName.terms_allEquivalent_closed) hW.words.some ccB
      strings hΛ.reg κχ count regχ χθ cover clH ccL cK₂ few₁ fewV
      (T := fun s ↦ true₃.pull (T'.incompatibleNodes s.2))
      (P₁.along υT (u' := (c₁, p₁.2)) ⟨hc₁, T.refl _ _⟩)
    -- We omit the conditions of L, and come to the whole forcing.
    let Q' := (Q.pull g).pull (.fst (Φ.TwoStep × (K × K')) W)
    let e₂ : Projection Q'.TwoStep (X.pull (.fst (Φ.TwoStep × (K × K')) W)).TwoStep := {
      toFun x := (x.1, (x.2, p₂.2.2))
      mono _ _ l := ⟨l.1, l.2, trivial⟩
      lift := fun x y l ↦ ⟨(y.1, y.2.1), ⟨l.1, l.2.1⟩, le_rfl, Q'.refl _ _, trivial⟩ }
    have safe : PosetPreservesRegular Q'.TwoStep θ :=
      (coveredByTerms (Q.pull g) (h₀.pull g).canCorrectNames _).dense.safe
        (closed_safe (cX _) reg ccB)
    obtain ⟨p₃, h₃, b⟩ := exists_branch_of_covers T'
      (early (l₁.beside K') (l₂.beside E) tK₂ (hΛ.prod hE)) (one_lt_aleph0.trans_le infτ) safe inf
      r.below (prod_small inf (count.trans_le χθ) (few₁.trans_le lt)) (f := fun s ↦ s.2.2)
      (P₂.along e₂ (u' := (p₂.1, p₂.2.1)) le_rfl)
    exact ⟨p₃, h₃.trans ((true₃.mono h₂).trans
      ((true₂.mono (show υT (c₁, p₁.2) ≤ p₁ from ⟨hc₁, T.refl _ _⟩)).trans (true₂.mono h₁))), b⟩
  -- We come to the coherent choices. We consider pairs of conditions of the forcing in which the
  -- lifting exists, over one condition of the base with Q. So beside M we have two copies of the
  -- partial orderings which have been added.
  have hW := hR.prod hΛ
  let D₁ : CoverOfBase (.fst Φ.TwoStep K) (seeBase r Φ K Λ) τ _ _ :=
    CoverOfBase.down (e := uniformBase r Φ K Λ) (cov cK hW) (uniformBase_onto r)
  have few : LeavesFewAnswers τ ((M × (r.UniformCondition × Λ)) × ((K' × E) × (K' × E))) :=
    𝔟.leavesFewAnswers fun b hb ↦
      have inf := (𝔟.high b hb).aleph0_lt.le
      have s := (SplitsAt.closed inf (cK'.mono ((𝔟.le b hb).trans τχ))).prod (hE.splits b hb) inf
      ((base b hb).factors (𝔟.high b hb) ((hW.splits b hb).prod (s.prod s inf) inf)).down
        (projectionOfIso (OrderIso.prodAssoc _ _ _).symm) (iso_onto _)
  have onL := (uniformAlong Q (Φ.forget LC)).mapFirst_onto
    (e := (seeBase r Φ K Λ).comp (.fst Φ.TwoStep K)) fun x ↦ ⟨((x, ρ₀), o), le_rfl⟩
  have onC : ((PosetName.fst _).comp (seeCohen r Φ K Λ) :
      Projection (WithName r (uniformAlong Q (Φ.forget LC)) K Λ) _).HasDenseImage := fun x ↦
    ⟨((((x.1, (⊤ : (Φ.prodName LC).TwoStep).2.1), (x.2, ρ₀.2)), o), Classical.arbitrary D), le_rfl⟩
  have square := D₁.squareKeepsCofinality (h₀.pull (seeNames Φ l₁)) lt ((cX l₁).mono lt) reg lt
    (extras r _ L pts K Λ) (((cL.refines inf).pull _).both ((cU.refines infτ).pull _))
    (PosetName.terms_prod_closed
      (PosetName.terms_pull_closed (closed_of_directed (cL.mono lt).fixed) onL)
      (PosetName.terms_pull_closed (closed_of_directed cU.fixed) onC)) few
  exact (G.coherentChoices (σ := ((h₀.pull (seeNames Φ l₁)).pull (seeBase r Φ K Λ)).toTrue) pts.fine
    (fun x ↦ ⟨(x, ((lab₀, fun z ↦ SmallSupport.empty τ r.low.pos _), Classical.arbitrary _)),
      le_rfl⟩) lt square).descend (toWhole_onto r Q l₁ l₂) inf
    ((early l₁ l₂ tK hΛ).transfer (PosetName.mapFirst _ (uniformBase r Φ K Λ))
      (PosetName.mapFirst_onto _ (uniformBase_onto r)) (.refl _) fun _ ↦ rfl)

end

end PreparedCardinal

end TreeProperty
