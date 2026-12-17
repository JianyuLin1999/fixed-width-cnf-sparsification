import ExchangeCount

/-!
# Assigning witnesses of local failures
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {C' : Finset V} {P : Finset V → Prop} {f : V → ℕ}
         {ι : Type*} {D : Finset ι} {L : ι → Finset V} {Q : ι → Finset V → Prop}
         {b₀ : ℕ}

def assignLocal (H : Graph V) (D : Finset ι) (L : ι → Finset V)
    (Q : ι → Finset V → Prop) (f : V → ℕ) (v : V) :=
  H.filter fun E => ∃ i ∈ D, struck (Q i) f (E ∩ L i) v

theorem local_points (h : LocalSystem H W D L Q b₀) (hb : Based H W)
    (hf : Injective f) : Points W H (assignLocal H D L Q f) := by
  constructor
  · intro E he
    have hn : ¬ Legal H E := fun hl => hl E he Subset.rfl
    rw [h.iff_legal E (hb E he).2] at hn
    push Not at hn
    obtain ⟨i,hi,hq⟩ := hn
    obtain ⟨v,hv⟩ := edge_witness (h.system i hi) hf hq
    exact ⟨v,(hb E he).2 (inter_subset_left hv.1),mem_filter.mpr ⟨he,i,hi,hv⟩⟩
  · intro v _ E he
    obtain ⟨hk,i,_,hv⟩ := mem_filter.mp he
    exact ⟨inter_subset_left hv.1,hk⟩

theorem struck_union (H : Graph V) (W X : Finset V) (D : Finset ι) (L : ι → Finset V)
    (Q : ι → Finset V → Prop) (f : V → ℕ) :
    seen W (assignLocal H D L Q f) X ⊆ D.biUnion (fun i => rejected (Q i) f (X ∩ L i)) := by
  intro v hv
  have hn := (mem_filter.mp hv).2
  unfold Legal at hn
  push Not at hn
  obtain ⟨E,he,hs⟩ := hn
  obtain ⟨_,i,hi,hu⟩ := mem_filter.mp he
  have h₁ := struck_mono hu (inter_subset_inter hs (Subset.rfl (s := L i)))
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨h₁.1,h₁⟩⟩

theorem load_sum (h : Multiplicity D L b₀) (X : Finset V) :
    ∑ i ∈ D, (X ∩ L i).card ≤ b₀ * X.card := by
  calc
    _ = ∑ i ∈ D, ∑ v ∈ X, if v ∈ L i then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_boole]
      simp
      congr 1
    _ = ∑ v ∈ X, (D.filter fun i => v ∈ L i).card := by
      rw [sum_comm]
      simp only [sum_boole,Nat.cast_id]
    _ ≤ ∑ _v ∈ X, b₀ := sum_le_sum fun v _ => h v
    _ = _ := by simp [mul_comm]



end
end Flagship.Containers.Routing
