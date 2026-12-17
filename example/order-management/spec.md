# Order, Payment, Inventory and Returns Management Specification

## 1. Order management

- R01: An order has one or more order lines.
- R02: The quantity of an order line is an integer of 1 or more.
- R03: The order state is one of: order accepted, paid, shipped, delivered, cancelled, returned.
- R04: When an order is accepted, stock for the ordered quantity is reserved.
- R05: If the available stock is insufficient, the order is not accepted.
- R06: If payment is not completed within 30 minutes of order acceptance, the order is cancelled.
- R07: A paid order cannot be cancelled.

## 2. Price management

- R08: A product price has a validity start date-time and a validity end date-time.
- R09: The validity periods of prices for the same product must not overlap.
- R10: The product price valid at the time of the order is recorded in the order line.
- R11: The payment amount is calculated from the product price valid at the time of payment.
- R12: A change of the product price after the order is accepted does not change the order amount.
- R13: Product prices exclude tax.

## 3. Discounts, consumption tax and shipping

- R14: Members get a discount of 10% of the product total.
- R15: If the product total is 10,000 yen or more, 1,000 yen is discounted.
- R16: If several discount conditions are met, all the discounts are applied.
- R17: The product total after discounts is 0 yen or more.
- R18: Consumption tax is the product total after discounts multiplied by 10%, with the fraction rounded down.
- R19: If the tax-inclusive product total is 5,000 yen or more, shipping is free.
- R20: If the tax-exclusive product total is under 5,000 yen, shipping is 500 yen.
- R21: The payment amount is the sum of the product total after discounts, the consumption tax and the shipping fee.

## 4. Payment management

- R22: An order whose payment succeeds moves to paid.
- R23: More than one successful payment for the same order is not allowed.
- R24: When a payment request times out, the payment request is resent.
- R25: When a payment success notification is received, the order moves to paid regardless of its current state.
- R26: A payment success notification for a cancelled order is invalid.

## 5. Inventory management

- R27: The available stock is the real stock minus the reserved quantity.
- R28: The available stock is always 0 or more.
- R29: When an order is cancelled, the reserved quantity is released.
- R30: When payment succeeds, the ordered quantity is subtracted from the real stock.
- R31: When shipping, the shipped quantity is subtracted from the real stock.
- R32: When shipping is completed, the reserved quantity is released.
- R33: Every paid order must be shippable.

## 6. Returns management

- R34: An order within 14 days of delivery can be returned.
- R35: An order 14 or more days after delivery cannot be returned.
- R36: Partial returns are allowed per order line.
- R37: The cumulative returned quantity must not exceed the ordered quantity.
- R38: On a return, the unit price at the time of the order multiplied by the returned quantity is refunded.
- R39: The refund includes the consumption tax of the returned products.
- R40: The cumulative refund must not exceed the actual payment amount.
- R41: The quantity of returned products is added to the real stock.
- R42: An order whose return is completed moves to returned.
- R43: No new return is accepted for a returned order.

## 7. System-wide constraints

- R44: A cancelled order must not be shipped.
- R45: An order whose payment has not succeeded must not be shipped.
- R46: A shipped order must not be cancelled because of stock shortage.
- R47: The real stock is always 0 or more.
- R48: The payment amount minus the cumulative refund is always 0 yen or more.
- R49: For every combination of valid order state and operation, whether the operation is allowed must be uniquely determined.
- R50: The same initial state, inputs and event sequence must not produce more than one different result.
