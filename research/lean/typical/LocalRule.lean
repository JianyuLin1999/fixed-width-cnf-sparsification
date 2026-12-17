import BoxBinary

/-!
# A deterministic exact union of boxes for every local input
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
variable [DecidableEq U] [DecidableEq V] [Fintype X] [Fintype Y]


def bitLaw (p : ℝ) (hp : 0 < p) (ho : p < 1) := Law.coin p hp.le ho.le

def mark (x : Bool) := if x then red else white

theorem marked (hp : 0 < p) (ho : p < 1) :
    (bitLaw p hp ho).Carries mark (start p hp ho).colors := by
  intro f
  simp [bitLaw,Law.toss,State.average,start,State.θ,mark]

omit [Fintype X] in
theorem Law.mapped {Y : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
    {μ : Law X} {ν : Law Y} {f : X → Y} (hf : μ.Carries f ν) :
    (μ.iid I).Carries (fun a i => f (a i)) (ν.iid I) := by
  apply Law.carries_prod
  intro g
  unfold Law.iid
  rw [Law.factors _ (fun i a => g i (f a))]
  exact prod_congr rfl (fun i _ => hf (g i))

structure Rule (J U : Type) [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] where
  book : Book U
  play : (Grid J U → Bool) → Pack J U
  has : ∀ x, Fits (play x) book
  out : ∀ x v, v ∈ paint (play x) ↔ x v = true
  cap : ∀ x, (play x).card ≤ Fintype.card (Grid J U)

variable {B : Book U} {P : Pack J U}

theorem prune (hp : Fits P B) :
    ∃ Q ⊆ P, Fits Q B ∧ paint Q = paint P ∧ Q.card ≤ Fintype.card (Grid J U) := by
  have he : ∀ v ∈ paint P, ∃ A ∈ P, v ∈ cells A := fun _ hv => mem_biUnion.mp hv
  choose! f hf hg using he
  let Q := (paint P).image f
  have hq : Q ⊆ P := by
    intro _ h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact hf v hv
  refine ⟨Q,hq,fun _ ha => hp _ (hq ha),?_,card_image_le.trans (card_le_univ _)⟩
  ext v
  constructor
  · intro h
    obtain ⟨A,hA,hv⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨A,hq hA,hv⟩
  exact fun h => mem_biUnion.mpr ⟨_,mem_image_of_mem _ h,hg v h⟩

theorem Stage.fixed (M : Stage J U X) (h : M.Finishes) (hp : 0 < p) (ho : p < 1) :
    ∃ R : Rule J U, R.book = M.book ∧
      ((bitLaw p hp ho).iid _).E (fun x => (↑(R.play x).card:ℝ)) ≤ M.cost (start p hp ho) := by
  let f := fun x : Grid J U → Bool => fun i => mark (x i)
  choose w hw using fun x => M.law.find_small fun w => ((M.play (f x) w).card:ℝ)
  choose A ha hb hc hd using fun x => prune (M.has (f x) (w x))
  have he : ∀ x v, v ∈ paint (A x) ↔ x v = true := by
    intro x v
    rw [hc]
    constructor
    · intro hv
      have hv' := M.valid (f x) (w x) v hv
      cases h' : x v <;> simp_all [f,mark]
    intro hx
    exact h (f x) (w x) v (by simp [f,mark,hx])
  refine ⟨⟨M.book,A,hb,he,hd⟩,rfl,?_⟩
  unfold cost prior
  rw [←Law.mapped (marked hp ho) (fun y => M.law.E fun z => ↑(M.play y z).card)]
  exact Law.mono _ fun x => (Nat.cast_le.mpr (card_le_card (ha x))).trans (hw x)

end
end Typical.Boxes
