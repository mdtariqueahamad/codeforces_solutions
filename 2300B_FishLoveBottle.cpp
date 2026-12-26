#include <iostream>
#include <climits>
using namespace std;

long long firstRound(long long v, long long limit, long long step) {

    if (v <= limit) return 0;
    if (step >= 0) return LLONG_MAX;

    long long s = -step;
    return (v - limit + s - 1) / s;
}

int main() {
    int t;
    cin >> t;

    while (t--) {
        long long n, m, l1, r1, l2, r2;
        cin >> n >> m >> l1 >> r1 >> l2 >> r2;

        long long d = l2 - l1;

        long long a = firstRound(n, l1, d - 1);
        long long b = firstRound(m, d, -d - 1);
        long long c = firstRound(n, l1 - d + 1, d - 1);

        cout << (b < a && b <= c ? "Fish" : "Cat") << endl;
    }
    return 0;
}