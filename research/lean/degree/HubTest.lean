import HubCenter

/-!
# Testing an untruncated inequality on centered uniform hypergraphs
-/
namespace Flagship.Containers.Routing.Hub
open Finset Function Fragments
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H A G : Graph V} {W U E S T B : Finset V}
variable {m r l : ℕ} {a q c x κ : ℝ}

def General (r : ℕ) (q a c : ℝ) : Prop :=
  ∀ (U : Type u) [Fintype U] (A : Graph U) (D : Finset U), ranked A D r →
    ∀ x, Heavy q x A → c*x ≤ loss (odds a) A D

def Sparse (r l : ℕ) (q a c : ℝ) : Prop :=
  ∀ (U : Type u) [Fintype U] (A : Graph U) (D : Finset U), Centered A D r l →
    ∀ x, Heavy q x A → c*x ≤ loss (odds a) A D

omit [DecidableEq V] in
theorem Centered.rank (h : Centered H W r l) : ranked H W r :=
  fun E he => ⟨(h.based E he).1,(h.based E he).2,(h.uniform E he).le⟩

variable [Fintype V]

theorem pay_center (ht : Sparse.{u} r l q a c) (ha : 0 ≤ a) (hq : 0 < q)
    (hr : 2 ≤ r) (hb : Based H W) (he : ∀ E ∈ H, E.card = r)
    (hs : l * H.card ≤ Fintype.card V) (hh : Heavy q x H) (v : V) :
    c*x ≤ loss (odds a) H W + a := by
  let i : Fin r := ⟨1,by omega⟩
  let j : Fin r := ⟨0,by omega⟩
  have h : i ≠ j := by simp [i,j]
  have hj := centered h v hb he hs
  have hw : ranked H W r := fun E hE => ⟨(hb E hE).1,(hb E hE).2,(he E hE).le⟩
  have hc : Heavy q x (attach H v i j) := by
    intro G hG
    exact transfer hq.le (sheet_heavy i hq.le hh) hG
      (fun E hE => hG.1 E (mem_union_left _ hE))
  refine (ht _ _ _ hj _ hc).trans ?_
  rw [←sheet_loss i (odds a) H W]
  refine hub_loss ha (line_field h W v) (mem_insert_self _ _) (omit_center h W v)
    (sheet_rank hw i).base hj.based ?_
  intro E hE
  rcases mem_union.mp hE with h₁|h₁
  · exact Or.inl h₁
  obtain ⟨u,_,rfl⟩ := mem_image.mp h₁
  exact Or.inr (mem_insert_self _ _)

end
end Flagship.Containers.Routing.Hub
