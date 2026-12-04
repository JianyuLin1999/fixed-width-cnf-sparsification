import KSampleGadget

/-! Integer parameters for a fixed-width sampled block. All bounds are
eventual only in the sampling parameter; the width k stays fixed. -/
namespace ExactWidth.Sample
open Finset Filter Phase9.LocalBarrier
open Phase9.SampleBridge (small)
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A fixed degree binomial lower bound with a completely explicit constant. -/
theorem choose_lower (h j : ℕ) (large : 2*j ≤ h) :
    h^j ≤ (2^j*j.factorial)*h.choose j := by
  have hlow := Nat.pow_le_choose (α:=ℚ) j h
  have hnat : (h+1-j)^j ≤ h.choose j*j.factorial := by
    have := (div_le_iff₀ (by positivity : (0:ℚ)<j.factorial)).mp hlow
    exact_mod_cast this
  have two : h ≤ 2*(h+1-j) := by omega
  calc h^j ≤ (2*(h+1-j))^j := Nat.pow_le_pow_left two _
       _ = 2^j*(h+1-j)^j := mul_pow ..
       _ ≤ 2^j*(h.choose j*j.factorial) := Nat.mul_le_mul_left _ hnat
       _ = _ := by ring

theorem level_mono {a b h : ℕ} (ab : a≤b) (half : b≤h/2) :
    h.choose a≤h.choose b := by
  induction ab with
  | refl => rfl
  | step ab ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem code_price (k u : ℕ) (hk : 2≤k) (hu : k+2≤u)
    (hcost : (1+(k+12)*k)*k≤u)
    (size : Fintype.card V = u^(k+12)) :
    Fintype.card (Code k V) ≤ u^((u^(k+12))^(k-1)*u) := by
  let h := u^(k+12)
  have up : 0<u := by omega
  have hp : 0<h := pow_pos up _
  have vp : 0<Fintype.card V := size ▸ hp
  have b := Phase9.SampleRoom.small_count (V:=V) k vp
  have e := Phase9.SampleRoom.small_count (V:=V) (k-1) vp
  change (small (V:=V) k).card ≤ (k+1)*(Fintype.card V)^k at b
  rw [size] at b e
  change (small (V:=V) k).card ≤ (k+1)*h^k at b
  change (small (V:=V) (k-1)).card ≤ (k-1+1)*h^(k-1) at e
  rw [show k-1+1=k by omega] at e
  have base : (small (V:=V) k).card + 1 ≤ u^(1+(k+12)*k) := by
    have one : 1 ≤ h^k := pow_pos hp _
    calc _ ≤ (k+1)*h^k + h^k := by omega
         _ = (k+2)*h^k := by ring
         _ ≤ u*h^k := Nat.mul_le_mul_right _ hu
         _ = _ := by simp [h,pow_add,pow_mul]
  have expn : (1+(k+12)*k)*(small (V:=V) (k-1)).card ≤ h^(k-1)*u := by
    calc _ ≤ (1+(k+12)*k)*(k*h^(k-1)) := Nat.mul_le_mul_left _ e
         _ = ((1+(k+12)*k)*k)*h^(k-1) := by ring
         _ ≤ u*h^(k-1) := Nat.mul_le_mul_right _ hcost
         _ = _ := Nat.mul_comm .. 
  rw [code_count]
  calc _ ≤ (u^(1+(k+12)*k))^(small (V:=V) (k-1)).card := Nat.pow_le_pow_left base _
       _ = u^((1+(k+12)*k)*(small (V:=V) (k-1)).card) := (pow_mul ..).symm
       _ ≤ _ := Nat.pow_le_pow_right up expn

theorem mass_price (k u : ℕ) (hk : 2≤k) (hu : 3≤u)
    (hcost : 2*(2^k*k.factorial)*k^k ≤ u) (hlarge : 2*k≤u^(k+12)) :
    let h:=u^(k+12)
    2*((u*(h^(k-1)*u))*(k*u).choose k) ≤ h.choose k := by
  dsimp only
  let h:=u^(k+12)
  let A:=2^k*k.factorial
  have up : 0<u := by omega
  have ap : 0<A := by dsimp [A]; positivity
  have ub : u ≤ u^10 := by simpa using Nat.pow_le_pow_right up (by decide : 1≤10)
  have hs : k-1+1=k := by omega
  apply Nat.le_of_mul_le_mul_right (c:=A) _ ap
  calc
    _ ≤ 2*((u*(h^(k-1)*u))*(k*u)^k)*A := by
       exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)))
    _ = (2*A*k^k)*u^(k+2)*h^(k-1) := by rw [mul_pow,pow_add]; ring
    _ ≤ u^10*u^(k+2)*h^(k-1) := by gcongr; exact hcost.trans ub
    _ = h^(k-1)*h := by rw [←pow_add,show 10+(k+2)=k+12 by omega]; exact Nat.mul_comm ..
    _ = h^k := by rw [←pow_succ,hs]
    _ ≤ A*h.choose k := choose_lower h k hlarge
    _ = _ := Nat.mul_comm ..

theorem collision_price (k u : ℕ) (hk : 2≤k) (hu : 3≤u)
    (hcost : 4*(2^(2*k)*(2*k).factorial)≤u)
    (hlarge : 2*(2*k)≤u^(k+12)) (half : k*u≤u^(k+12)/2) :
    let h:=u^(k+12)
    4*(u*(h^(k-1)*u))^2 ≤ h.choose (k*u) := by
  dsimp only
  let h:=u^(k+12)
  let j:=2*k
  let A:=2^j*j.factorial
  have up : 0<u := by omega
  have ap : 0<A := by dsimp [A]; positivity
  have sj : j≤k*u := by dsimp [j]; nlinarith
  apply le_trans _ (level_mono sj half)
  apply Nat.le_of_mul_le_mul_right (c:=A) _ ap
  have u5 : u^5≤h^2 := by
    dsimp [h]; rw [←pow_mul]; exact Nat.pow_le_pow_right up (by omega)
  calc
    _ = (4*A)*u^4*h^((k-1)*2) := by rw [pow_mul]; ring
    _ ≤ u*u^4*h^((k-1)*2) := by gcongr
    _ = u^5*h^((k-1)*2) := by ring
    _ ≤ h^2*h^((k-1)*2) := Nat.mul_le_mul_right _ u5
    _ = h^j := by rw [←pow_add]; congr 1; dsimp [j]; omega
    _ ≤ A*h.choose j := choose_lower h j hlarge
    _ = _ := Nat.mul_comm ..

/-- For every sufficiently large u at the indicated parameters, all tests
of small population mass are simultaneously rare on one distinct sample,
which is legal for a dense k-uniform positive block. -/
def Sampled (k u : ℕ) : Prop :=
  let h := u^(k+12)
  let V := Fin h
  let s := k*u
  let q := h^(k-1)*u
  let M := u*q
  ∃ R H : Finset (Finset V), R⊆level s ∧ R.card=M ∧
    (∀ e∈H,e.card=k) ∧ h.choose k≤2*H.card ∧
    (∀ Z∈R,∀ e∈H,¬e⊆Z) ∧
    ∀ (K : Finset (Finset V)) (N : Finset V → Finset V),
      (∀ P∈K,P.card≤k-1 ∧ (N P).card≤k) →
      ((level s).filter (survives K N)).card≤h.choose s/u^8 →
      (R.filter (survives K N)).card<q

theorem eventually_sample (k : ℕ) (hk : 2≤k) :
    ∀ᶠ u : ℕ in atTop, Sampled k u := by
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop (4*k),
    eventually_ge_atTop ((1+(k+12)*k)*k),
    eventually_ge_atTop (2*(2^k*k.factorial)*k^k),
    eventually_ge_atTop (4*(2^(2*k)*(2*k).factorial))] with u hu huk des mass col
  let h:=u^(k+12)
  let s:=k*u
  let q:=h^(k-1)*u
  let M:=u*q
  let V:=Fin h
  let N:=h.choose s
  let m0:=N/u^8
  have cardV : Fintype.card V = h := Fintype.card_fin _
  have up : 0<u := by omega
  have uh : u≤h := by dsimp [h]; simpa using Nat.pow_le_pow_right up (show 1≤k+12 by omega)
  have uh2 : u^2≤h := Nat.pow_le_pow_right up (by omega : 2≤k+12)
  have hs : s≤h/2 := by dsimp [s]; apply (Nat.le_div_iff_mul_le (by decide : 0<2)).2; nlinarith
  have hp : 0<q := by dsimp [q,h]; positivity
  have cheap := Phase9.SampleRoom.cheap_room (N:=N) (u:=u) (q:=q)
      (D:=m0) (K:=Fintype.card (Code k V)) (M:=M) hu hp rfl
      (code_price k u hk (by omega) des cardV)
      (show 4*u^3*m0≤N by
        have ub : 4*u^3≤u^8 := by
          have a : 4≤u^5 := (by decide : 4≤3^5).trans (Nat.pow_le_pow_left hu _)
          calc 4*u^3 ≤ u^5*u^3 := Nat.mul_le_mul_right _ a
               _ = _ := by rw [←pow_add]
        exact (Nat.mul_le_mul_right _ ub).trans (by rw [mul_comm]; exact Nat.div_mul_le_self ..))
      (collision_price k u hk hu col (by omega) hs)
  obtain ⟨R,layer,sz,miss,safe,emp⟩ := gadget (V:=V) k s M q m0 (by simpa only [cardV] using cheap)
  have den := mass_price k u hk hu mass (by omega)
  rw [cardV] at miss
  refine ⟨R,missing k R,layer,sz,(missing_spec k R).1,?_,safe,?_⟩
  · change h.choose k≤2*(missing k R).card
    change 2*(M*s.choose k)≤h.choose k at den
    omega
  · intro K NZ bounds cap
    exact emp K NZ bounds cap
end ExactWidth.Sample
