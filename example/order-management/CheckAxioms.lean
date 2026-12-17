/-
  Direct Lean 4 formalization of spec.md (order, payment, inventory, returns).
  Each requirement group is modeled separately. Unknown values and functions
  are kept as arguments or structure fields. No axioms are declared.
-/
namespace OrderSpec

/-- R03: order states. -/
inductive St where
  | accepted   -- order accepted
  | paid       -- paid
  | shipped    -- shipped
  | delivered  -- delivered
  | cancelled  -- cancelled
  | returned   -- returned
  deriving DecidableEq, Repr

/-! ## Payment success notification (R22, R25, R26) -/

/-- Handling of a payment success notification. `some s` is the next state;
`none` means the notification is treated as invalid (no transition). -/
abbrev Notify := St → Option St

-- R25: When a payment success notification is received, the order moves to paid regardless of its current state.
def R25 (n : Notify) : Prop := ∀ s, n s = some St.paid

-- R26: A payment success notification for a cancelled order is invalid.
-- Whatever "invalid" means exactly (ignored, rejected, kept as is), it at least
-- means the notification does not move the order to paid.
def R26 (n : Notify) : Prop := n St.cancelled ≠ some St.paid

/-- P1/P2: no notification handler satisfies R25 and R26. -/
theorem R25_R26_inconsistent : ¬ ∃ n : Notify, R25 n ∧ R26 n := by
  rintro ⟨n, h25, h26⟩
  exact h26 (h25 St.cancelled)

/-- P6: under R25 a delivered or returned order goes back to paid. -/
theorem R25_regresses (n : Notify) (h : R25 n) :
    n St.delivered = some St.paid ∧ n St.returned = some St.paid :=
  ⟨h _, h _⟩

/-- R33 applied after the regression: a paid order must be shippable, so an
order that was already delivered becomes shippable again. -/
def R33 (shippable : St → Prop) : Prop := shippable St.paid

theorem R25_R33_reship (n : Notify) (shippable : St → Prop)
    (h25 : R25 n) (h33 : R33 shippable) :
    ∃ s', n St.delivered = some s' ∧ shippable s' :=
  ⟨St.paid, h25 _, h33⟩

/-! ## Inventory (R04, R27, R28, R30, R31, R32, R33, R47) -/

structure Inv where
  actual   : Int  -- real stock
  reserved : Int  -- reserved quantity
  deriving DecidableEq, Repr

-- R27: The available stock is the real stock minus the reserved quantity.
def available (i : Inv) : Int := i.actual - i.reserved

-- R28: The available stock is always 0 or more.
abbrev R28 (i : Inv) : Prop := 0 ≤ available i

-- R47: The real stock is always 0 or more.
abbrev R47 (i : Inv) : Prop := 0 ≤ i.actual

/-- Effects of the operations. The text only states the changed quantity;
H1 (frame) says the other quantity does not change. -/
-- R04: When an order is accepted, reserve stock for the ordered quantity.
def accept (q : Int) (i : Inv) : Inv := { i with reserved := i.reserved + q }
-- R30: When payment succeeds, subtract the ordered quantity from the real stock.
def pay (q : Int) (i : Inv) : Inv := { i with actual := i.actual - q }
-- R31: When shipping, subtract the shipped quantity from the real stock.
def ship (q : Int) (i : Inv) : Inv := { i with actual := i.actual - q }
-- R32: When shipping is completed, release the reserved quantity.
def shipDone (q : Int) (i : Inv) : Inv := { i with reserved := i.reserved - q }

-- R05: If the available stock is insufficient, do not accept the order.
abbrev R05_allows (q : Int) (i : Inv) : Prop := q ≤ available i

/-- P6 (conditional on H1): start with 1 unit, accept an order of 1 (allowed by
R05), pay: available stock becomes -1, breaking R28. -/
theorem pay_breaks_R28 :
    let i0 : Inv := ⟨1, 0⟩
    R28 i0 ∧ R47 i0 ∧ R05_allows 1 i0 ∧ R28 (accept 1 i0) ∧
    ¬ R28 (pay 1 (accept 1 i0)) := by
  decide

/-- P6 (conditional on H1): shipping that order then makes actual stock -1,
breaking R47. So the paid order is not shippable without breaking R47 (R33). -/
theorem ship_breaks_R47 :
    let i0 : Inv := ⟨1, 0⟩
    ¬ R47 (ship 1 (pay 1 (accept 1 i0))) := by
  decide

/-- Over the full lifecycle of one unit, actual stock falls by 2 (H1). -/
theorem lifecycle_double_decrement (a r q : Int) :
    (shipDone q (ship q (pay q (accept q ⟨a, r⟩)))) = ⟨a - 2 * q, r⟩ := by
  simp [shipDone, ship, pay, accept]
  omega

/-! ## Price periods (R08, R09, R10) -/

/-- R08: a price entry has a start time, an end time and a price. -/
structure PriceEntry where
  start : Nat
  stop  : Nat
  price : Nat
  deriving DecidableEq, Repr

/-- Reading R09_closed: the period is [start, stop]. -/
def coversClosed (e : PriceEntry) (t : Nat) : Prop := e.start ≤ t ∧ t ≤ e.stop
/-- Reading R09_halfOpen: the period is [start, stop). -/
def coversHalfOpen (e : PriceEntry) (t : Nat) : Prop := e.start ≤ t ∧ t < e.stop

-- R09: Validity periods of prices for the same product must not overlap.
def R09_closed (es : List PriceEntry) : Prop :=
  ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → ∀ t, ¬ (coversClosed e₁ t ∧ coversClosed e₂ t)
def R09_halfOpen (es : List PriceEntry) : Prop :=
  ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → ∀ t, ¬ (coversHalfOpen e₁ t ∧ coversHalfOpen e₂ t)

-- R10: Record the product price valid at the time of the order in the order line.
-- There must be a valid price at the order time for R10 to be satisfiable.
def R10_possible (es : List PriceEntry) (t : Nat) : Prop :=
  ∃ e ∈ es, coversClosed e t ∧ coversHalfOpen e t

/-- P3: a price table that satisfies R08/R09 (both readings) can leave a time
with no valid price; R10 then cannot record anything and nothing says whether
the order is accepted. -/
theorem price_gap :
    let es := [PriceEntry.mk 0 10 100]
    R09_closed es ∧ R09_halfOpen es ∧ ¬ R10_possible es 20 := by
  refine ⟨?_, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ hne
    simp at h₁ h₂; subst h₁; subst h₂; exact absurd rfl hne
  · intro e₁ h₁ e₂ h₂ hne
    simp at h₁ h₂; subst h₁; subst h₂; exact absurd rfl hne
  · rintro ⟨e, he, ⟨_, h⟩, _⟩
    simp at he; subst he; simp at h

/-- P5: adjacent periods [0,10] and [10,20] overlap under the closed reading
and do not overlap under the half-open reading. -/
theorem price_boundary_reading :
    let es := [PriceEntry.mk 0 10 100, PriceEntry.mk 10 20 200]
    ¬ R09_closed es ∧ R09_halfOpen es := by
  refine ⟨?_, ?_⟩
  · intro h
    exact h (PriceEntry.mk 0 10 100) (by simp) (PriceEntry.mk 10 20 200) (by simp)
      (by decide) 10 (by simp [coversClosed])
  · intro e₁ h₁ e₂ h₂ hne t ⟨c₁, c₂⟩
    simp at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      simp_all [coversHalfOpen] <;> omega

/-! ## Price at order time vs payment time (R10, R11, R12) -/

/-- Reading R12_sameAmount: the "order amount" of R12 is the goods total that the
payment amount is based on. -/
structure PriceTiming where
  priceAt : Nat → Nat   -- valid price of the item at a time
  tOrder  : Nat
  tPay    : Nat
  qty     : Nat

-- R10: Record the product price valid at the time of the order in the order line.
def recorded (p : PriceTiming) : Nat := p.priceAt p.tOrder * p.qty
-- R11: The payment amount is calculated from the product price valid at the time of payment.
def payBase (p : PriceTiming) : Nat := p.priceAt p.tPay * p.qty
-- R12: A change of the product price after the order is accepted does not change the order amount.
abbrev R12_sameAmount (p : PriceTiming) : Prop := payBase p = recorded p

/-- P2 (conditional on R12_sameAmount): price changes from 100 to 200 between
order (t=0) and payment (t=10, within 30 minutes). -/
theorem R11_R12_conflict :
    let p : PriceTiming := ⟨fun t => if t < 5 then 100 else 200, 0, 10, 1⟩
    ¬ R12_sameAmount p := by
  decide

/-! ## Discounts, tax, shipping (R14–R21) -/

-- Three readings of how R14, R15 and R16 combine (G = goods total).
-- R14: Members get a discount of 10% of the product total.
-- R15: If the product total is 10,000 yen or more, discount 1,000 yen.
-- R16: If several discount conditions are met, apply all the discounts.
/-- Reading A: both discounts are computed from the undiscounted total. -/
def discA (member : Bool) (G : Nat) : Nat :=
  G - (if member then G / 10 else 0) - (if G ≥ 10000 then 1000 else 0)
/-- Reading B: 10% first, the 10,000 threshold is checked on the reduced total. -/
def discB (member : Bool) (G : Nat) : Nat :=
  let g1 := if member then G - G / 10 else G
  if g1 ≥ 10000 then g1 - 1000 else g1
/-- Reading C: 1,000 first, then 10% of the remainder. -/
def discC (member : Bool) (G : Nat) : Nat :=
  let g1 := if G ≥ 10000 then G - 1000 else G
  if member then g1 - g1 / 10 else g1

/-- P5: member with goods total 10,000 pays 8,000 / 9,000 / 8,100. -/
theorem discount_readings_differ :
    discA true 10000 = 8000 ∧ discB true 10000 = 9000 ∧ discC true 10000 = 8100 := by
  decide

/-- H2: amounts are whole yen. Then R14 has no exact value for G = 10,005
(10% = 1,000.5 yen) and the text gives no rounding rule. -/
theorem R14_no_whole_yen : ¬ ∃ d : Nat, 10 * d = 10005 := by
  rintro ⟨d, h⟩; omega

-- R17: The product total after discounts is 0 yen or more.
/-- No defect: reading A computed in integers never goes below 0. -/
theorem R17_holds_readingA (member : Bool) (G : Int) (hG : 0 ≤ G) :
    0 ≤ G - (if member then G / 10 else 0) - (if G ≥ 10000 then 1000 else 0) := by
  split <;> split <;> omega

-- R18: Consumption tax is the product total after discounts multiplied by 10%, with the fraction rounded down.
def tax (d : Nat) : Nat := d / 10

-- R19: If the tax-inclusive product total is 5,000 yen or more, shipping is free.
-- R20: If the tax-exclusive product total is under 5,000 yen, shipping is 500 yen.
/-- `incl` and `excl` are the tax-included and tax-excluded goods totals; which
totals they are (before or after discount) is left to the caller. -/
def R19 (fee : Nat → Nat → Nat) : Prop := ∀ incl excl, incl ≥ 5000 → fee incl excl = 0
def R20 (fee : Nat → Nat → Nat) : Prop := ∀ incl excl, excl < 5000 → fee incl excl = 500

/-- P1/P2: non-member, goods total 4,600. No discount applies (R14, R15), so
before and after discount are the same: excl = 4,600, tax = 460, incl = 5,060.
R19 gives 0 and R20 gives 500. No fee function satisfies both. -/
theorem R19_R20_inconsistent : ¬ ∃ fee, R19 fee ∧ R20 fee := by
  rintro ⟨fee, h19, h20⟩
  have a := h19 (4600 + tax 4600) 4600 (by decide)
  have b := h20 (4600 + tax 4600) 4600 (by decide)
  rw [a] at b; exact absurd b (by decide)

/-- Readings R19_post (incl = discounted + tax) and R20_pre (excl = undiscounted
total). Member, G = 5,000: discounted 4,500, incl 4,950 < 5,000, excl 5,000.
Neither rule applies; the fee is not determined (P3). -/
theorem shipping_gap_readings :
    let d := discA true 5000
    d = discB true 5000 ∧ d = discC true 5000 ∧
    ¬ (d + tax d ≥ 5000) ∧ ¬ ((5000 : Nat) < 5000) := by
  decide

/-- Two different fees both satisfy R19 and R20 at that point. -/
theorem shipping_gap_two_fees :
    ∃ f₁ f₂ : Nat, f₁ ≠ f₂ ∧
      (4950 ≥ 5000 → f₁ = 0) ∧ ((5000 : Nat) < 5000 → f₁ = 500) ∧
      (4950 ≥ 5000 → f₂ = 0) ∧ ((5000 : Nat) < 5000 → f₂ = 500) :=
  ⟨0, 500, by decide, by decide, by decide, by decide, by decide⟩

-- R21: The payment amount is the sum of the product total after discounts, the consumption tax and the shipping fee.
def payment (d fee : Nat) : Nat := d + tax d + fee

/-! ## Refunds (R38, R39, R40, R48) -/

-- R38: On a return, refund the unit price at the time of the order multiplied by the returned quantity.
-- R39: The refund includes the consumption tax of the returned products.
-- R40: The cumulative refund must not exceed the actual payment amount.
/-- H3: R14 and R15 are the only discounts, so a member with G = 10,000 gets a
discounted total between 8,000 and 9,000 under any reading. -/
abbrev H3_bounds (d : Nat) : Prop := 8000 ≤ d ∧ d ≤ 9000

theorem readings_satisfy_H3 :
    H3_bounds (discA true 10000) ∧ H3_bounds (discB true 10000) ∧
    H3_bounds (discC true 10000) := by decide

/-- P2 (conditional on H3): member buys one item at 10,000 and returns it.
R19 makes shipping free (incl ≥ 8,800), the payment is at most 9,900, but R38
requires a refund of at least 10,000 (plus tax by R39). R40 forbids it. -/
theorem refund_exceeds_payment (d fee itemTax : Nat) (hd : H3_bounds d)
    (h19 : d + tax d ≥ 5000 → fee = 0) :
    ¬ (10000 * 1 + itemTax ≤ payment d fee) := by
  obtain ⟨h1, h2⟩ := hd
  have hfee : fee = 0 := h19 (by unfold tax; omega)
  subst hfee
  unfold payment tax
  omega

/-- P5: the tax "of the returned item" (R39) is not defined. Two items at 15
yen: order tax floor(30 × 0.1) = 3. Per-item floor gives 1 + 1 = 2 for two
separate returns; the proportional share gives 3. -/
theorem return_tax_readings :
    tax 30 = 3 ∧ tax 15 + tax 15 = 2 := by decide

/-! ## Return deadline (R34, R35) -/

-- R34: An order within 14 days of delivery can be returned.
def R34 (canReturn : Nat → Prop) : Prop := ∀ days, days ≤ 14 → canReturn days
-- R35: An order 14 or more days after delivery cannot be returned.
def R35 (canReturn : Nat → Prop) : Prop := ∀ days, days ≥ 14 → ¬ canReturn days

/-- P1/P2: at exactly 14 days R34 allows a return and R35 forbids it. -/
theorem R34_R35_inconsistent : ¬ ∃ c, R34 c ∧ R35 c := by
  rintro ⟨c, h34, h35⟩
  exact h35 14 (Nat.le_refl _) (h34 14 (Nat.le_refl _))

/-! ## Partial returns (R36, R37, R42, R43) -/

/-- Reading R42_any: any completed return moves the order to returned.
Reading R42_all: only returning the whole quantity does. -/
def stateAfterReturn_any (_returned _ordered : Nat) : St := St.returned
def stateAfterReturn_all (returned ordered : Nat) : St :=
  if returned = ordered then St.returned else St.delivered

-- R37: The cumulative returned quantity must not exceed the ordered quantity.
def R37_allows (already more ordered : Nat) : Prop := already + more ≤ ordered
-- R43: Do not accept a new return for a returned order.
def R43_allows (s : St) : Prop := s ≠ St.returned

/-- P2 (conditional on R42_any): order of 2, return 1. R37 still allows 1 more
(R36 permits partial returns), but the order is returned and R43 rejects it. -/
theorem partial_return_blocked :
    R37_allows 1 1 2 ∧ ¬ R43_allows (stateAfterReturn_any 1 2) := by
  simp [R37_allows, R43_allows, stateAfterReturn_any]

/-- P5: under R42_all the second return is accepted. -/
theorem partial_return_readings :
    ¬ R43_allows (stateAfterReturn_any 1 2) ∧ R43_allows (stateAfterReturn_all 1 2) := by
  simp [R43_allows, stateAfterReturn_any, stateAfterReturn_all]

/-! ## Duplicate payment through resend (R23, R24) -/

/-- H4: a request whose response timed out may still have succeeded at the
payment provider. Each request is listed with whether it succeeded. -/
-- R23: Do not allow more than one successful payment for the same order.
abbrev R23 (outcomes : List Bool) : Prop := (outcomes.filter id).length ≤ 1

/-- P6 (conditional on H4): first request succeeds but times out; R24 forces a
resend; the resend succeeds. Two successes break R23. -/
theorem resend_double_success : ¬ R23 [true, true] := by decide

/-! ## Operation permissibility (R07, R43, R44, R45, R49) -/

inductive Op where
  | cancel | pay | ship | deliver | ret
  deriving DecidableEq, Repr

/-- Constraints on `allowed` that the text states. -/
def OpRules (allowed : St → Op → Bool) : Prop :=
  -- R07: A paid order cannot be cancelled.
  allowed St.paid Op.cancel = false ∧
  -- R43: Do not accept a new return for a returned order.
  allowed St.returned Op.ret = false ∧
  -- R44: A cancelled order must not be shipped.
  allowed St.cancelled Op.ship = false ∧
  -- R45: An order whose payment has not succeeded must not be shipped.
  allowed St.accepted Op.ship = false

-- R49: For every combination of valid order state and operation, whether the operation is allowed must be uniquely determined.
def R49 : Prop :=
  ∃ allowed : St → Op → Bool, OpRules allowed ∧ ∀ b, OpRules b → b = allowed

/-- P7: whether an accepted order may be cancelled by the customer is decided by
no requirement (R06 is an automatic cancellation, R07 covers paid only).
Two permission tables differ there and both satisfy every stated rule. -/
theorem R49_violated : ¬ R49 := by
  rintro ⟨a, _, huniq⟩
  let a₁ : St → Op → Bool := fun s o =>
    match s, o with
    | St.paid, Op.cancel => false
    | St.returned, Op.ret => false
    | St.cancelled, Op.ship => false
    | St.accepted, Op.ship => false
    | St.accepted, Op.cancel => true
    | _, _ => true
  let a₂ : St → Op → Bool := fun s o =>
    match s, o with
    | St.accepted, Op.cancel => false
    | _, _ => a₁ s o
  have h₁ : a₁ = a := huniq a₁ (by simp [OpRules, a₁])
  have h₂ : a₂ = a := huniq a₂ (by simp [OpRules, a₂, a₁])
  have : a₁ St.accepted Op.cancel = a₂ St.accepted Op.cancel := by rw [h₁, h₂]
  exact absurd this (by decide)

end OrderSpec


#print axioms OrderSpec.R11_R12_conflict
#print axioms OrderSpec.R14_no_whole_yen
#print axioms OrderSpec.R17_holds_readingA
#print axioms OrderSpec.R19_R20_inconsistent
#print axioms OrderSpec.R25_R26_inconsistent
#print axioms OrderSpec.R25_R33_reship
#print axioms OrderSpec.R34_R35_inconsistent
#print axioms OrderSpec.R49_violated
#print axioms OrderSpec.discount_readings_differ
#print axioms OrderSpec.partial_return_blocked
#print axioms OrderSpec.partial_return_readings
#print axioms OrderSpec.pay_breaks_R28
#print axioms OrderSpec.price_boundary_reading
#print axioms OrderSpec.price_gap
#print axioms OrderSpec.refund_exceeds_payment
#print axioms OrderSpec.resend_double_success
#print axioms OrderSpec.return_tax_readings
#print axioms OrderSpec.ship_breaks_R47
#print axioms OrderSpec.shipping_gap_two_fees
