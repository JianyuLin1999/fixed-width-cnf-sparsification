import PinPrice

/-!
# Counting deletions that contain the specified site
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

def cores (v : Fin n) (j : ℕ) (S : Finset (Fin n)) :=
  (powersetCard j S).filter fun Z => v ∈ Z

theorem core_count (hv : v ∈ S) (hj : 0 < j) :
    (cores v j S).card = (S.card-1).choose (j-1) := by
  rw [←card_erase_of_mem hv,←card_powersetCard]
  refine card_bij' (fun Z _ => Z.erase v) (fun T _ => insert v T) ?_ ?_ ?_ ?_
  · intro Z hz
    obtain ⟨hz,hv⟩ := mem_filter.mp hz
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hz
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ hs,by rw [card_erase_of_mem hv,hc]⟩
  · intro T ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    have hn : v ∉ T := fun h => notMem_erase _ _ (hs h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hv (hs.trans (erase_subset ..)),
      by rw [card_insert_of_notMem hn];omega⟩,mem_insert_self ..⟩
  · exact fun _ hz => insert_erase (mem_filter.mp hz).2
  exact fun _ ht => erase_insert fun h => notMem_erase _ _ ((mem_powersetCard.mp ht).1 h)

theorem above_count (v : Fin n) (hj : 0 < j) :
    (above j {v}).card = (n-1).choose (j-1) := by
  have h : above j {v} = cores v j univ := by
    ext U
    simp [above_iff,cores,mem_powersetCard]
  rw [h,core_count (mem_univ _) hj,card_univ,Fintype.card_fin]

theorem above_many (v : Fin n) (hj : 0 < j) (s : ℕ) :
    (above (j+s) {v}).card * (j+s-1).choose (j-1) =
      (above j {v}).card * (n-j).choose s := by
  rw [above_count v (by omega : 0 < j+s),above_count v hj,Nat.choose_mul (by omega : j-1 ≤ j+s-1),
    show n-1-(j-1)=n-j by omega,show j+s-1-(j-1)=s by omega]

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
