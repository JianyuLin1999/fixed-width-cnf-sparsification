import PinRepair

/-!
# Repaired free set with a controlled number of new sites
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

theorem restore (hd : 0 < d) (hb : 0 < b)
    (hm : m + t*d = n) (hZ : Z.card + r = m) (hm' : 2*m ≤ n)
    (hn : 0 < n) (ha : rich G d Z ((n-Z.card)%d))
    (hu : available G d (Z ∪ U)) (hz : Disjoint U Z)
    (hs : fits d b r U.card) (ht : 8*b*d*d*T.card ≤ r) :
    ∃ W, available G d (Z ∪ W) ∧ W.card = r ∧ Disjoint W Z ∧ Disjoint W T ∧
      b * (W \ U).card ≤ 3*r := by
  have hh := (Nat.mul_le_mul_left (8*b*d*d) (card_le_card (show T \ Z ⊆ T from sdiff_subset))).trans ht
  have hm₀ : r+t*d = n-Z.card := by omega
  obtain ⟨h₁,h₂,_,h₄⟩ := repair_sizes hd hb hm₀ (by omega) hs hh (by omega)
  have h₃ := spare_size hd hb (by omega : r ≤ n) hn hh _ (Nat.mod_lt (n-Z.card) hd)
  obtain ⟨N,hN,hzN,hhN⟩ := second ha ((Nat.mod_le ..).trans (Nat.sub_le ..)) h₃
    (disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp hw).2 hv)
  obtain ⟨M,hM,hzM⟩ := hu
  have hM' : (holes M).card = Z.card + U.card := by rw [hzM,card_union_of_disjoint hz.symm]
  obtain ⟨P,hP,hp,hc,hw,hl⟩ := repair hd hm hM hN hhN (by rw [hzM]; exact subset_union_left)
    hzN h₁ (by omega)
  refine ⟨P \ Z,?_,by rw [card_sdiff_of_subset hP,hc];omega,
    disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2,?_,?_⟩
  · rw [union_sdiff_of_subset hP]
    exact hp
  · exact disjoint_left.mpr fun _ h h' => disjoint_left.mp hw (mem_sdiff.mp h).1
      (mem_sdiff.mpr ⟨h',(mem_sdiff.mp h).2⟩)
  have hh' : (P \ Z) \ U ⊆ P \ holes M := by
    rw [hzM]
    intro v hv
    obtain ⟨h,h'⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun hv =>
      (mem_union.mp hv).elim (mem_sdiff.mp h).2 h'⟩
  have := card_le_card hh'
  exact (Nat.mul_le_mul_left b (by omega)).trans h₄

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
