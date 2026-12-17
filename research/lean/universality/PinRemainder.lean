import PinLoss
import PivotAll

/-!
# Assembly on the nondivisible subsequence
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

variable {o₀ v₀ : Fin n} {R Q : Finset (Fin n → Fin n)} {𝒜 : Host n}

variable {τ : Fin n → Fin n}

theorem flexible (ha : source G d v k) (hd : 0 < d) (hx : ¬d ∣ n)
    (hk : n%d ≤ k+1) (hm : m+t*d=n) :
    ∃ W, available G d W ∧ W.card = m := by
  have hu : 0 < n%d := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hx)
  have he : 0 < (above (n%d) {v}).card := by
    rw [above_count v hu]
    exact Nat.choose_pos (Nat.sub_le_sub_right (Nat.mod_le ..) 1)
  have hh := ha _ hu hk ⟨n/d,Nat.mod_add_div' ..⟩
  unfold supplied at hh
  obtain ⟨U,hU⟩ := card_pos.mp (show
    0 < ((above (n%d) {v}).filter (available G d)).card by omega)
  obtain ⟨hU,M,hM,rfl⟩ := mem_filter.mp hU
  have hc := (above_iff.mp hU).1
  have hs : n%d ≤ m := by rw [←hm,Nat.add_mul_mod_self_right];exact Nat.mod_le ..
  have h := holes_size hM.1
  exact release hM (Nat.le_of_mul_le_mul_right (by omega) hd) hm

theorem finish_graph (hx : ¬(Δ+1) ∣ n)
    (hf : ∀ m, possible n (Δ+1) m → Fills G A (Δ+1) Δ (rho (Δ+1)) m) :
    AllDegree (G ∪ A) Δ := by
  intro H hh hd
  let M := cliques H (Δ+1)
  let m := (holes M).card
  let F := residue H (Δ+1)
  have ht : Tiles H (Δ+1) M := clique_tiles hd
  have hm : m + M.card * (Δ+1) = n := holes_size ht.1
  have hu : 0 < m := by
    by_contra! h
    apply hx
    exact ⟨M.card,by rw [mul_comm];omega⟩
  have hs : F ⊆ pairs n := (residue_sub ..).trans hh
  have hv : vertices F ⊆ holes M := residue_on hh hd
  obtain ⟨W,⟨N,hN,rfl⟩,hc,l,hl⟩ := place_residue hu rfl (hf m ⟨hu,M.card,hm⟩) hs
    (deg_subset hd (residue_sub ..)) (residue_gap hh hd) hv
  exact join_copies (Nat.succ_pos _) ht hN hc.symm hv hl

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
