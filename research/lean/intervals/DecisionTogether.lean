import DecisionRefine

/-!
# Simultaneously imposing any collection of local cover constraints
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}

variable {P : Finset V → Prop} {cost : Finset V → ℝ}
variable {Q R : Finset V → Finset V → Prop}

variable {ι : Type*} {L : ι → Graph V} {x d : ι → ℝ} {K : ℝ}

theorem linear (K : ℝ) (S C : Finset V) (hs : S ⊆ C)
    {a b : ℝ} (h : (b-δ)*a ≤ δ*(1+a)*K) :
    Pays (fun U => K*U.card) S C δ a b := by
  intro A hA
  have hd : Disjoint S A :=
    disjoint_left.mpr fun _ hv hu => (mem_sdiff.mp (hA hu)).2 hv
  have hn : 0 ≤ ((C \ S).card:ℝ) - A.card :=
    sub_nonneg.mpr (by exact_mod_cast card_le_card hA)
  refine (mul_le_mul_of_nonneg_right h hn).trans_eq ?_
  dsimp only
  rw [card_union_of_disjoint hd,card_sdiff_of_subset hs,Nat.cast_add,
    Nat.cast_sub (card_le_card hs)]
  ring

theorem together (hw : ∀ i, Legal (L i) ∅)
    (step : ∀ i S C, S ⊆ C → C ⊆ W → Legal (L i) S → ¬ Ready (L i) (x i) (d i) S C →
      ∃ a b, 0 < d i ∧ 0 ≤ a ∧ Pays cost S C (d i) a b ∧
        LocalMaps (residual (L i) S (C \ S)) (C \ S) (x i) (d i) a b) :
    Partition (fun I => ∀ i, Legal (L i) I) cost
      (fun T C => ∀ i, Ready (L i) (x i) (d i) T C) ∅ W := by
  refine iterate (fun _ _ hi hs i => (hi i).mono hs) hw (empty_subset _) ?_
  intro S C hp hs hc hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  obtain ⟨a,b,hd,ha,hc',hl⟩ := step i S C hs hc (hp i) hi
  exact refine_cell (fun _ hh => hh i) hs hd ha hi hl hc'

theorem family {k : ι → ℝ} {n : ι → ℕ}
    (hr : ∀ i, ranked (L i) W (n i))
    (hq : ∀ i, 0 < x i) (hd : ∀ i, 0 < d i) (hd' : ∀ i, d i < 4)
    (hk : ∀ i, 0 < k i)
    (hc : ∀ i, (4-d i)*(k i*x i) ≤ d i*(1+k i*x i)*K)
    (h : ∀ i, Intensity V (n i) (x i) (k i) 4) :
    Partition (fun I => ∀ i, Legal (L i) I) (fun U => K*U.card)
      (fun T C => ∀ i, Ready (L i) (x i) (d i) T C) ∅ W := by
  refine together (fun i E he hs => (hr i E he).1.ne_empty (subset_empty.mp hs)) ?_
  intro i S C hs _ hl _
  have hp := mul_pos (hk i) (hq i)
  refine ⟨_,4,hd i,hp.le,linear K _ _ hs (hc i),?_⟩
  exact from_intensity (hk i) (hq i) (by norm_num : (0:ℝ) < 4) (hd' i) (h i)
    (fun E he => (residual_ok hl (fun F hf => (hr i F hf).2.2) E he).2.2) _

end Decision
end
end Flagship.Containers.Routing
