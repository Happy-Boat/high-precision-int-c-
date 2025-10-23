#include<iostream>
#include<algorithm>
#include<string>
#include<cctype>
#include<stdexcept>
#include<cassert>
#include<complex>
#include<numeric>
#include<cmath>
#include<vector>

using namespace std;

const double pi = acos(-1);

void fft(vector<complex<double>>& a, bool invert) {
	int n = a.size();
	if (n == 1) return;
	vector<complex<double>> a0(n / 2), a1(n / 2);
	for (int i = 0; 2 * i < n; ++i) {
		a0[i] = a[2 * i];
		a1[i] = a[2 * i + 1];
	}
	fft(a0, invert);
	fft(a1, invert);
	double theta = 2 * pi / n * (invert ? -1 : 1);
	complex<double> w(1), wn(cos(theta), sin(theta));
	for (int i = 0; 2 * i < n; ++i) {
		a[i] = a0[i] + w * a1[i];
		a[i + n / 2] = a0[i] - w * a1[i];
		if (invert) {
			a[i] /= 2;
			a[i + n / 2] /= 2;
		}
		w *= wn;
	}
}

vector<int> multiply_fft(const vector<int>& a, const vector<int>& b) {
	vector<complex<double>> fa(a.begin(), a.end());
	vector<complex<double>> fb(b.begin(), b.end());
	int n = 1;
	while (n < a.size() + b.size()) n <<= 1;
	fa.resize(n);
	fb.resize(n);
	fft(fa, false);
	fft(fb, false);
	for (int i = 0; i < n; ++i) fa[i] *= fb[i];
	fft(fa, true);
	vector<int> result(n);
	for (int i = 0; i < n; ++i)
		result[i] = round(fa[i].real());
	return result;
}

class HighPrecisionInt {
private:
	string num;
	size_t len;
	bool sign;   //1表示正数，0表示负数 
private:
	void remove_leading_zeros() {
		if (len < 1) return;
		size_t start = 0;
		while (start < len - 1 && num[start] == '0')
			start++;
		num = num.substr(start);
		len = num.length();
		if (num == "0") {
			sign = true;
		}
	}
	bool abs_greater(const HighPrecisionInt& x) const {
		if (len != x.len) return len > x.len;
		return num > x.num;
	}
	bool abs_equal(const HighPrecisionInt& x) const {
		return len == x.len && num == x.num;
	}
	HighPrecisionInt non_negative_add(const HighPrecisionInt& x) const {
		string result = "";
		size_t new_len = max(len, x.len) + 1;
		short* a = new short[new_len]();
		short* b = new short[new_len]();
		short* c = new short[new_len]();
		assert(len <= new_len && x.len <= new_len);
		for (int i = 0; i < len; ++i) {
			a[i] = num[len - i - 1] - '0';
		}
		for (int i = 0; i < x.len; ++i) {
			b[i] = x.num[x.len - i - 1] - '0';
		}
		for (int i = 0; i < new_len - 1; ++i) {
			c[i] += a[i] + b[i];
			c[i + 1] += c[i] / 10;
			c[i] %= 10;
		}
		for (int i = 0; i < new_len; ++i) {
			result.push_back(c[i] + '0');
		}
		reverse(result.begin(), result.end());
		delete[] a;
		delete[] b;
		delete[] c;
		return HighPrecisionInt(result);
	}
	HighPrecisionInt non_negative_dec(const HighPrecisionInt& x) const {
		string result = "";
		short* a = new short[len]();
		short* b = new short[len]();
		short* c = new short[len]();
		assert(len >= x.len);
		for (int i = 0; i < len; ++i) {
			a[i] = num[len - i - 1] - '0';
		}
		for (int i = 0; i < x.len; ++i) {
			b[i] = x.num[x.len - i - 1] - '0';
		}
		for (int i = 0; i < len; ++i) {
			c[i] += a[i] - b[i];
			if (i < len - 1 && c[i] < 0) {
				c[i] += 10;
				c[i + 1] -= 1;
			}
		}
		for (int i = 0; i < len; ++i) {
			result.push_back(c[i] + '0');
		}
		reverse(result.begin(), result.end());
		delete[] a;
		delete[] b;
		delete[] c;
		return HighPrecisionInt(result);
	}
	HighPrecisionInt non_negative_mul(const HighPrecisionInt& x) const {
		if (num == "0" || x.num == "0") {
			return HighPrecisionInt("0");
		}
		vector<int> a, b;
		for (auto it = num.rbegin(); it != num.rend(); ++it)
			a.push_back(*it - '0');
		for (auto it = x.num.rbegin(); it != x.num.rend(); ++it)
			b.push_back(*it - '0');
		vector<int> conv = multiply_fft(a, b);
		int carry = 0;
		for (size_t i = 0; i < conv.size(); ++i) {
			int total = conv[i] + carry;
			conv[i] = total % 10;
			carry = total / 10;
		}
		while (carry > 0) {
			conv.push_back(carry % 10);
			carry /= 10;
		}
		string product = "";
		for (auto it = conv.rbegin(); it != conv.rend(); ++it) {
			product.push_back(*it + '0');
		}
		return HighPrecisionInt(product);
	}
	HighPrecisionInt non_negative_div_2() const {
		string m = "";
		int carry = 0;
		for (char c : num) {
			int d = (c - '0') + carry * 10;
			int u = d / 2;
			carry = d % 2;
			m.push_back(u + '0');
		}
		return HighPrecisionInt(m);
	}
	HighPrecisionInt non_negative_div(const HighPrecisionInt& x) const {
		if (x.num == "1") return *this;
		if (x.num == "0") {
			throw invalid_argument("division by zero");
		}
		HighPrecisionInt l("0");
		HighPrecisionInt r = *this;
		HighPrecisionInt ans("0");
		while (l <= r) {
			HighPrecisionInt mid = l + r;
			mid = mid.non_negative_div_2();
			HighPrecisionInt mid_mul_x = mid.non_negative_mul(x);
			if (mid_mul_x > *this) {
				r = mid - HighPrecisionInt("1");
			}
			else {
				ans = mid;
				l = mid + HighPrecisionInt("1");
			}
		}
		return ans;
	}
public:
	HighPrecisionInt(const string& n = "0")
	{
		if (n[0] == '-' && n.length() > 1) {
			num = n.substr(1);
			len = n.length() - 1;
			sign = false;
			remove_leading_zeros();
		}
		else if (n[0] == '+' && n.length() > 1) {
			num = n.substr(1);
			len = n.length() - 1;
			sign = true;
			remove_leading_zeros();
		}
		else if (isdigit(n[0])) {
			num = n;
			len = n.length();
			sign = true;
			remove_leading_zeros();
		}
		else {
			throw invalid_argument("not a valid number");
		}
	}
	string get_abs() const {
		return num;
	}
	string get_value() const {
		if (sign) {
			return num;  
		}
		else {
			return "-" + num;  
		}
	}
	friend ostream& operator<<(ostream& os, const HighPrecisionInt& x) {
		if (!x.sign && x.num != "0") {  
			os << "-";
		}
		os << x.num;
		return os;
	}
	friend istream& operator>>(istream& is, HighPrecisionInt& x) {
		string s;
		is >> s;
		x = HighPrecisionInt(s);
		return is;
	}
	HighPrecisionInt operator+(const HighPrecisionInt& x) const  {
		if (sign == x.sign) {
			HighPrecisionInt res =  non_negative_add(x);
			res.sign = sign;
			return res;
		}
		else {
			if (abs_greater(x)) {
				HighPrecisionInt res = non_negative_dec(x);
				res.sign = sign;
				return res;
			}
			else {
				HighPrecisionInt res = x.non_negative_dec(*this);
				res.sign = x.sign;
				return res;
			}
		}
	}
	HighPrecisionInt operator-(const HighPrecisionInt& x) const{
		HighPrecisionInt neg_x = x;
		neg_x.sign = !neg_x.sign;
		if (neg_x.num == "0") neg_x.sign = true;
		return *this + neg_x;
	}
	HighPrecisionInt& operator+=(const HighPrecisionInt& x) {
		*this = *this + x;
		return *this;
	}
	HighPrecisionInt& operator-=(const HighPrecisionInt& x) {
		*this = *this - x;
		return *this;
	}
	HighPrecisionInt operator-() const {
		HighPrecisionInt res = *this;
		if (res.num != "0") {  
			res.sign = !res.sign;
		}
		return res;
	}
	HighPrecisionInt operator*(const HighPrecisionInt& x) const {
		HighPrecisionInt res = non_negative_mul(x);
		res.sign = (sign == x.sign);
		return res;
	}
	HighPrecisionInt& operator*=(const HighPrecisionInt& x) {
		*this = *this * x;
		return *this;
	}
	HighPrecisionInt operator/(const HighPrecisionInt& x) const {
		HighPrecisionInt q = non_negative_div(x);
		if (q.num == "0") q.sign = true;
		else {
			q.sign = (sign == x.sign);
		}
		return q;
	}
	HighPrecisionInt operator/=(const HighPrecisionInt& x) {
		*this = *this / x;
		return *this;
	}
	HighPrecisionInt operator%(const HighPrecisionInt& x) const {
		HighPrecisionInt q = *this / x;
		HighPrecisionInt r = *this - q * x;
		return r;
	}
	HighPrecisionInt& operator%=(const HighPrecisionInt& x) {
		*this = *this % x;
		return *this;
	}
	bool operator>(const HighPrecisionInt& x) const {
		if (sign != x.sign) {
			return sign; 
		}
		else {
			if (sign) {
				return abs_greater(x);
			}
			else {
				return x.abs_greater(*this);
			}
		}
	}
	bool operator<(const HighPrecisionInt& x) const {
		if (sign != x.sign) {
			return !sign; 
		}
		else {
			if (sign) {
				return x.abs_greater(*this);
			}
			else {
				return abs_greater(x);
			}
		}
	}
	bool operator>=(const HighPrecisionInt& x) const {
		return *this > x || *this == x;
	}
	bool operator<=(const HighPrecisionInt& x) const {
		return *this < x || *this == x;
	}
	bool operator==(const HighPrecisionInt& x) const {
		return sign == x.sign && abs_equal(x);
	}
	bool operator!=(const HighPrecisionInt& x) const {
		return !(*this == x);
	}
};

