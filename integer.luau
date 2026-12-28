--!optimize 2
--!native

const DOUBLE_PRECISION_WARNING = true
const ALLOW_NUMBER_IN_CREATE = true

local int64 = {}
local int64_mt = {}

int64_mt.__index = int64_mt

export type Int64 = {
	lo: number,
	hi: number,
}

local function get_digit(c: number?): number?
	if not c then
		return nil
	end

	if c >= 48 and c <= 57 then -- '0' to '9'
		return c - 48
	elseif c >= 65 and c <= 90 then -- 'A' to 'Z'
		return c - 55
	elseif c >= 97 and c <= 122 then -- 'a' to 'z'
		return c - 87
	end
end

const TWO_32 = 2^32

-- lol
local function strtoull(str: string, base: number?): (number, number)
	local len = #str

	local orig_idx = 1
	local idx = orig_idx
	local b = base or 0

	if b < 0 or b == 1 or b > 36 or b % 1 ~= 0 then
		error('invalid base, expected integer between 2 and 36')
	end

	while idx <= len do
		local c = str:byte(idx, idx)

		if c == 32 or (c >= 9 and c <= 13) then
			idx += 1
		else
			break
		end
	end

	-- dont need negative implementation

	if (b == 0 or b == 16) and idx + 1 <= len then
		local c0 = str:sub(idx, idx)
		local c1 = str:sub(idx + 1, idx + 1)

		if c0 == '0' and (c1 == 'x' or c1 == 'X') then
			local d2 = get_digit(str:byte(idx + 2, idx + 2))

			if d2 and d2 < 16 then
				idx += 2
				b = 16
			else
				error(`malformed hexadecimal number`)
			end
		end
	end

	if b == 0 then
		b = (idx <= len and str:sub(idx, idx) == '0') and 8 or 10 -- octal or decimal
	end

	local lo, hi = 0, 0

	local any = false
	local overflow = false

	while idx <= len do
		local digit = get_digit(str:byte(idx, idx))

		if not digit or digit >= b then
			break
		end

		any = true
		idx += 1

		if not overflow then
			local prod_lo = lo * b + digit
			local carry = prod_lo // TWO_32
			local prod_hi = hi * b + carry

			if prod_hi >= TWO_32 then
				overflow = true
			else
				lo = prod_lo % TWO_32
				hi = prod_hi
			end
		end
	end

	while idx <= len do
		local c = str:byte(idx)
		if c == 32 or (c >= 9 and c <= 13) then
			idx += 1
		else
			error(`unexpected character '{string.char(c)}'`)
		end
	end

	if not any then
		error('expected valid integer')
	end

	if overflow then
		error('out of range')
	end
	
	return lo, hi
end

const DIGITS = '0123456789abcdefghijklmnopqrstuvwxyz'

local function u64_to_string(lo: number, hi: number, base: number?): string
	local b = base or 10

	assert(b >= 2 and b <= 36 and b % 1 == 0, 'invalid base, expected integer in range [2, 36]')

	if lo == 0 and hi == 0 then
		return '0'
	end

	if hi == 0 then
		if b == 10 then
			return tostring(lo)
		elseif b == 16 then
			return string.format('%X', lo)
		end
	end

	local str = ''

	while hi > 0 or lo > 0 do
		local qhi = hi // b
		local remhi = hi % b

		local combined = remhi * TWO_32 + lo
		local qlo = combined // b
		local rem = combined % b

		hi = qhi
		lo = qlo

		str ..= DIGITS:sub(rem + 1, rem + 1):upper()
	end

	return str:reverse()
end

local function create_int64(lo: number, hi: number): Int64
	return setmetatable({
		lo = lo or 0,
		hi = hi or 0
	}, int64_mt)
end

local function get_low_high(i64: Int64): (number, number)
	return i64.lo or 0, i64.hi or 0
end

-- arithmetic funcs

local function add(a: Int64, b: Int64)
	local lo = a.lo + b.lo
	local carry = lo >= TWO_32 and 1 or 0

	return create_int64(lo % TWO_32, (a.hi + b.hi + carry) % TWO_32)
end

local function sub(a: Int64, b: Int64)
	local a_lo, a_hi = a.lo, a.hi
	local b_lo, b_hi = b.lo, b.hi
	
	local lo = a_lo - b_lo
	local borrow = lo < 0 and 1 or 0
	
	return create_int64(lo % TWO_32, (a_hi - b_hi - borrow) % TWO_32)
end

local function mul32lo(a: number, b: number): number
	return ((a * (b // 0x10000)) % 0x10000 * 0x10000 + a * (b % 0x10000)) % TWO_32
end

local function mul(a: Int64, b: Int64)
	local a0, a1 = a.lo % 0x10000, a.lo // 0x10000
	local b0, b1 = b.lo % 0x10000, b.lo // 0x10000

	local p00 = a0 * b0
	local mid = a0 * b1 + a1 * b0 + p00 // 0x10000

	local lo = (mid % 0x10000) * 0x10000 + p00 % 0x10000
	local hi = a1 * b1 + mid // 0x10000 + mul32lo(a.lo, b.hi) + mul32lo(a.hi, b.lo)

	return create_int64(lo, hi % TWO_32)
end

local function divmod(a: Int64, b: Int64): (Int64, Int64)
	local a_lo, a_hi = a.lo, a.hi
	local b_lo, b_hi = b.lo, b.hi

	if b_lo == 0 and b_hi == 0 then
		error('divide by zero')
	end

	local q_lo, q_hi = 0, 0
	local rem_lo, rem_hi = 0, 0

	for i = 63, 0, -1 do
		local bit

		if i >= 32 then
			bit = bit32.band(
				bit32.rshift(a_hi, i - 32),
				1
			)
		else
			bit = bit32.band(
				bit32.rshift(a_lo, i),
				1
			)
		end

		local overflow = bit32.rshift(rem_hi, 31) ~= 0
		local carry = bit32.rshift(rem_lo, 31)

		rem_lo = bit32.bor(bit32.lshift(rem_lo, 1), bit)
		rem_hi = bit32.bor(bit32.lshift(rem_hi, 1), carry)

		local ge = overflow or rem_hi > b_hi or (rem_hi == b_hi and rem_lo >= b_lo)

		if ge then
			local borrow = rem_lo < b_lo and 1 or 0

			rem_lo = (rem_lo - b_lo) % TWO_32
			rem_hi = (rem_hi - b_hi - borrow) % TWO_32

			if i >= 32 then
				q_hi = bit32.bor(q_hi, bit32.lshift(1, i - 32))
			else
				q_lo = bit32.bor(q_lo, bit32.lshift(1, i))
			end
		end
	end
	
	return create_int64(q_lo, q_hi), create_int64(rem_lo, rem_hi)
end

-- metamethods

function int64_mt:__tostring(): string
	return u64_to_string(self.lo, self.hi)
end

function int64_mt:__add(b: Int64)
	assert(int64.is_int64(b), 'invalid argument #2, expected Int64')

	return add(self, b)
end

function int64_mt:__sub(b: Int64)
	assert(int64.is_int64(b), 'invalid argument #2, expected Int64')

	return sub(self, b)
end

function int64_mt:__mul(b: Int64)
	assert(int64.is_int64(b), 'invalid argument #2, expected Int64')

	return mul(self, b)
end

function int64_mt:__div(b: Int64)
	assert(int64.is_int64(b), 'invalid argument #2, expected Int64')

	local b_lo, b_hi = b.lo, b.hi

	if b_lo == 0 and b_hi == 0 then
		error('divide by zero')
	end

	local q = divmod(self, b)

	return q
end

int64_mt.__idiv = int64_mt.__div

function int64_mt:__mod(b: Int64)
	assert(int64.is_int64(b), 'invalid argument #2, expected Int64')

	local b_lo, b_hi = b.lo, b.hi

	if b_lo == 0 and b_hi == 0 then
		error('divide by zero')
	end

	local _, r = divmod(self, b)

	return r
end

function int64_mt:__eq(b: Int64)
	assert(int64.is_int64(b), 'invalid argument #2, expected Int64')

	local a_lo, a_hi = self.lo, self.hi
	local b_lo, b_hi = b.lo, b.hi

	return a_lo == b_lo and a_hi == b_hi
end

function int64_mt:__lt(b: Int64)
	assert(int64.is_int64(b), 'invalid argument #2, expected Int64')

	local a_lo, a_hi = self.lo, self.hi
	local b_lo, b_hi = b.lo, b.hi

	return a_hi < b_hi or a_hi == b_hi and a_lo < b_lo
end

function int64_mt:__gt(b: Int64)
	assert(int64.is_int64(b), 'invalid argument #2, expected Int64')

	local a_lo, a_hi = self.lo, self.hi
	local b_lo, b_hi = b.lo, b.hi

	return a_hi > b_hi or a_hi == b_hi and a_lo > b_lo
end
--

function int64.is_int64(obj_in_question: any): boolean
	if type(obj_in_question) ~= 'table' then
		return false
	end	

	return getmetatable(obj_in_question) == int64_mt
end

function int64.createu32(lo: number, hi: number)
	return create_int64(lo, hi)
end

function int64.create(value: string | number, base: number?): Int64
	if not ALLOW_NUMBER_IN_CREATE then
		assert(type(value) == 'string', `invalid argument #1, expected 'string' got {typeof(value)}`)
	else
		if type(value) ~= 'string' then
			assert(type(value) == 'number', `invalid argument #1, expected 'number' or 'string', got {typeof(value)}`)
		end

		if type(value) == 'number' then
			if DOUBLE_PRECISION_WARNING then
				warn('[INT64]: number was given to int64.create, numbers are only valid up to 2^53 (9007199254740992) before they begin losing precision, consider strings if you want n > 2^53')
				warn('[INT64]: numbers given will be rounded to remove fractional values')
			end

			value = tostring(math.round(value)) -- lol
			-- convert numbers to string for strtoull because we only have bit32 on normal numbers and im too lazy
			-- to implement "proper" conversion from double to int64
		end
	end
	
	local tn = tonumber(value, base)
	
	assert(tn, `invalid number passed to int64.create: {value} with base {base}`)
	
	value = value:gsub('%.%d+', '') -- remove any decimal values
	
	if #value == 0 or value:sub(1, 1) == '-' then
		error(`invalid argument #1, expected valid unsigned integer`)
	end

	if base ~= nil then
		assert(type(base) == 'number', `invalid argument #2, expected 'number' got {typeof(base)}`)
		assert(base >= 2 and base <= 36 and base % 1 == 0, `invalid argument #2, expected integer in range [2, 36]`)
	end

	local suc, lo, hi = pcall(strtoull, value, base)

	if not suc then
		error(`invalid integer: {lo}`)
	end

	return create_int64(lo, hi)
end

local function bit_operate(op: (number, number) -> number, a: Int64, ...: Int64): Int64
	assert(int64.is_int64(a), 'invalid argument #1, expected Int64')
	
	local lo, hi = a.lo, a.hi
	
	for i = 1, select('#', ...) do
		local b = select(i, ...)
		assert(int64.is_int64(b), `invalid argument #{i}, expected Int64`)
		lo, hi = op(lo, b.lo), op(hi, b.hi)
	end
	
	return create_int64(lo, hi)
end

function int64.band(a: Int64, ...: Int64): Int64
	return bit_operate(bit32.band, a, ...)
end

function int64.bor(a: Int64, ...: Int64): Int64
	return bit_operate(bit32.bor, a, ...)
end

function int64.bxor(a: Int64, ...: Int64): Int64
	return bit_operate(bit32.bxor, a, ...)
end

function int64.bnot(a: Int64): Int64
	assert(int64.is_int64(a), 'invalid argument #1, expected Int64')
	return create_int64(bit32.bnot(a.lo), bit32.bnot(a.hi))
end

function int64.btest(a: Int64, ...: Int64): boolean
	local r = int64.band(a, ...)
	return r.lo ~= 0 or r.hi ~= 0
end

const ONE = int64.createu32(1, 0)
function int64.getbit(a: Int64, idx: number): boolean
	return int64.btest(a, int64.lshift(ONE, idx))
end

local function shl(lo: number, hi: number, n: number): (number, number)
	if n >= 64 then
		return 0, 0
	elseif n >= 32 then
		return 0, bit32.lshift(lo, n - 32)
	elseif n == 0 then
		return lo, hi
	end
	
	return bit32.lshift(lo, n), bit32.bor(bit32.lshift(hi, n), bit32.rshift(lo, 32 - n))
end

local function shr(lo: number, hi: number, n: number): (number, number)
	if n >= 64 then
		return 0, 0
	elseif n >= 32 then
		return bit32.rshift(hi, n - 32), 0
	elseif n == 0 then
		return lo, hi
	end
	
	return bit32.bor(bit32.rshift(lo, n), bit32.lshift(hi, 32 - n)), bit32.rshift(hi, n)
end

function int64.lshift(a: Int64, n: number): Int64
	assert(int64.is_int64(a), 'invalid argument #1, expected Int64')
	assert(type(n) == 'number' and n % 1 == 0 and n >= 0, 'shift must be an unsigned integer')
	
	return create_int64(shl(a.lo, a.hi, n))
end

function int64.rshift(a: Int64, n: number): Int64
	assert(int64.is_int64(a), 'invalid argument #1, expected Int64')
	assert(type(n) == 'number' and n % 1 == 0 and n >= 0, 'shift must be an unsigned integer')
	
	return create_int64(shr(a.lo, a.hi, n))
end

function int64.arshift(a: Int64, n: number): Int64
	assert(int64.is_int64(a), 'invalid argument #1, expected Int64')
	assert(type(n) == 'number' and n % 1 == 0 and n >= 0, 'shift must be an unsigned integer')
	
	if n == 0 then
		return a
	end
	
	if a.hi < 0x80000000 then -- not signed
		return int64.rshift(a, n)
	end
	
	local fill = 0xFFFFFFFF
	
	if n >= 64 then
		return int64.max
	elseif n >= 32 then
		return create_int64(bit32.arshift(a.hi, n - 32), fill)
	end
	
	local lo = shr(a.lo, a.hi, n)
	
	return create_int64(lo, bit32.arshift(a.hi, n))
end

function int64.lrotate(a: Int64, n: number): Int64
	assert(int64.is_int64(a), 'invalid argument #1, expected Int64')
	assert(type(n) == 'number' and n % 1 == 0, 'shift must be an integer')
	
	n %= 64
	
	local l_lo, l_hi = shl(a.lo, a.hi, n)
	local r_lo, r_hi = shr(a.lo, a.hi, 64 - n)
	
	return create_int64(bit32.bor(l_lo, r_lo), bit32.bor(l_hi, r_hi))
end

function int64.rrotate(a: Int64, n: number): Int64
	return int64.lrotate(a, -n)
end

local function mask_field(field: number, width: number): Int64
	assert(field % 1 == 0 and width % 1 == 0, 'field and width must be integers')
	assert(field >= 0 and width >= 1 and field + width <= 64, 'bit range out of bounds')
	
	return create_int64(shr(0xFFFFFFFF, 0xFFFFFFFF, 64 - width))
end

function int64.extract(a: Int64, field: number, width: number?): Int64
	local mask = mask_field(field, width or 1)
	
	return int64.band(int64.rshift(a, field), mask)
end

function int64.replace(a: Int64, v: Int64, field: number, width: number?): Int64
	local mask = mask_field(field, width or 1)
	local cleared = int64.band(a, int64.bnot(int64.lshift(mask, field)))
	
	return int64.bor(cleared, int64.lshift(int64.band(v, mask), field))
end

function int64.countlz(a: Int64): number
	assert(int64.is_int64(a), 'invalid argument #1, expected Int64')
	
	if a.hi ~= 0 then
		return bit32.countlz(a.hi)
	else
		return 32 + bit32.countlz(a.lo)
	end
end

function int64.countrz(a: Int64): number
	assert(int64.is_int64(a), 'invalid argument #1, expected Int64')
	
	if a.lo ~= 0 then
		return bit32.countrz(a.lo)
	else
		return 32 + bit32.countrz(a.hi)
	end
end

function int64.bswap(a: Int64): number
	assert(int64.is_int64(a), 'invalid argument #1, expected Int64')
	
	return create_int64(bit32.byteswap(a.hi), bit32.byteswap(a.lo))
end

function int64.to_hex(a: Int64): string
	return u64_to_string(a.lo, a.hi, 16)	
end

int64.max = int64.createu32(0xFFFFFFFF, 0xFFFFFFFF)
int64.zero = int64.createu32(0, 0)

return int64
