import JumpStar

/-!
# A graph of order at least five cannot give a star after every deletion
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
variable {e : I → I → Prop} {o p i j : I}

theorem many (h : k+1 ≤ L.card) (i : I) : k ≤ (L.erase i).card := by
  by_cases hi : i ∈ L
  · rw [card_erase_of_mem hi]
    omega
  rw [erase_eq_of_notMem hi]
  omega

theorem same_hub (hl : 5 ≤ L.card) (ho : Hub e (L.erase i) o)
    (hp : Hub e (L.erase j) p) (h : o ≠ j) : o = p := by
  obtain ⟨v,hv,hv'⟩ := exists_mem_ne
    (show 1 < (((L.erase i).erase j).erase o).card from many (many (many hl i) j) o) p
  obtain ⟨hv₀,hv₁⟩ := mem_erase.mp hv
  obtain ⟨hv₂,hv₃⟩ := mem_erase.mp hv₁
  have hx : e v o := (ho.2 v hv₃ o ho.1 hv₀).mpr (Or.inr rfl)
  exact ((hp.2 v (mem_erase.mpr ⟨hv₂,mem_of_mem_erase hv₃⟩)
    o (mem_erase.mpr ⟨h,mem_of_mem_erase ho.1⟩) hv₀).mp hx).resolve_left hv'

theorem obstruction (hl : 5 ≤ L.card) (h : ∀ i ∈ L, ∃ o, Hub e (L.erase i) o) :
    False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨o,ho⟩ := h i hi
  have hm := mem_of_mem_erase ho.1
  obtain ⟨p,hp⟩ := h o hm
  obtain ⟨v,hv,hv'⟩ := exists_mem_ne (show 1 < (L.erase o).card from
    lt_of_lt_of_le (by decide : 1 < 4) (many hl o)) p
  have hv₁ := mem_of_mem_erase hv
  have hv₂ := mem_erase.mp hv
  have he : e v p := (hp.2 _ hv _ hp.1 hv').mpr (Or.inr rfl)
  obtain ⟨j,hj,_⟩ := exists_mem_ne
    (show 1 < (((L.erase v).erase p).erase o).card from many (many (many hl v) p) o) p
  obtain ⟨hj₀,hj₁⟩ := mem_erase.mp hj
  obtain ⟨hj₂,hj₃⟩ := mem_erase.mp hj₁
  obtain ⟨hj₄,hj₅⟩ := mem_erase.mp hj₃
  obtain ⟨a,ha⟩ := h j hj₅
  have heq := same_hub hl ho ha hj₀.symm
  subst a
  have hn := (ha.2 _ (mem_erase.mpr ⟨hj₄.symm,hv₁⟩)
    _ (mem_erase.mpr ⟨hj₂.symm,mem_of_mem_erase hp.1⟩) hv').mp he
  exact (mem_erase.mp hp.1).1 (hn.resolve_left hv₂.1)

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
